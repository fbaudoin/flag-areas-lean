module

public import FlagAreas.Geometry.FrameData
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Matrix.Normed

/-! Derivatives along the left-invariant vector fields and local polar coordinates. -/

open Filter Topology Matrix Complex
open scoped Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Geometry

variable {n : ℕ}

def flow (U : Frame n) (H : Mat n) (t : ℝ) : Mat n :=
  (U : Mat n) * NormedSpace.exp (t • H)

theorem flow_unitary (U : Frame n) {H : Mat n} (h : Skew H) (t : ℝ) :
    flow U H t ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  have hc : ContinuousStar (Mat n) := inferInstance
  refine mul_mem U.property (@NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (Mat n) _ _ _ _ hc (t • H) ?_)
  change (t • H)ᴴ = -(t • H)
  simp [conjTranspose_smul, show Hᴴ = -H from h]

@[simp] theorem flow_zero (U : Frame n) (H : Mat n) : flow U H 0 = (U : Mat n) := by
  simp [flow]

theorem flow_deriv (U : Frame n) (H : Mat n) (t : ℝ) :
    HasDerivAt (flow U H) (flow U H t * H) t := by
  have h := (hasDerivAt_exp_smul_const H t).const_mul (U : Mat n)
  rw [← mul_assoc] at h
  exact h

theorem entry_deriv {f : ℝ → Mat n} {v : Mat n} {t : ℝ} (h : HasDerivAt f v t)
    (r j : Fin n) : HasDerivAt (fun s => f s r j) (v r j) t :=
  (Matrix.entryLinearMap ℝ ℂ r j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

/-- Value, velocity and acceleration at time zero with differentiability nearby. -/
structure Jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x v w : E) : Prop where
  value : f 0 = x
  regular : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t
  velocity : HasDerivAt f v 0
  acceleration : HasDerivAt (deriv f) w 0

theorem entry_flow (U : Frame n) (H : Mat n) (r j : Fin n) :
    Jet (fun s => flow U H s r j) (U r j) (entry (U r) j H) (entry (U r) j (H^2)) := by
  refine ⟨by simp, Eventually.of_forall fun t => (entry_deriv (flow_deriv U H t) r j).differentiableAt,
    ?_, ?_⟩
  · have h := entry_deriv (flow_deriv U H 0) r j
    rw [flow_zero] at h
    exact h
  · have h := entry_deriv ((flow_deriv U H 0).mul_const H) r j
    rw [flow_zero, mul_assoc, ← sq] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun t =>
      (entry_deriv (flow_deriv U H t) r j).deriv)

theorem deriv_im {f : ℝ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => (f s).im) v.im t := imCLM.hasFDerivAt.comp_hasDerivAt t h

theorem deriv_re {f : ℝ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => (f s).re) v.re t := reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem deriv_conj {f : ℝ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => conj (f s)) (conj v) t := conjCLE.hasFDerivAt.comp_hasDerivAt t h


variable {f : ℝ → ℂ} {z v w : ℂ}

theorem mass_deriv {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (conj (f t) * v).re) t := by
  have H := deriv_re (h.mul (deriv_conj h))
  have he (s : ℝ) : (f s * conj (f s)).re = ‖f s‖ ^ 2 := by
    rw [mul_conj, ofReal_re, normSq_eq_norm_sq]
  convert H using 1
  · exact funext fun s => (he s).symm
  · simp; ring

theorem Jet.mass (h : Jet f z v w) :
    Jet (fun s => ‖f s‖ ^ 2) (‖z‖ ^ 2) (2 * (conj z * v).re)
      (2 * ((v * conj v).re + (conj z * w).re)) := by
  refine ⟨by rw [h.value], h.regular.mono fun t ht =>
    (mass_deriv ht.hasDerivAt).differentiableAt, ?_, ?_⟩
  · simpa only [h.value] using mass_deriv h.velocity
  · have H := (deriv_re ((deriv_conj h.velocity).mul h.acceleration)).const_mul 2
    rw [h.value, h.velocity.deriv, mul_comm (conj v), add_re] at H
    exact H.congr_of_eventuallyEq (h.regular.mono fun t ht => (mass_deriv ht.hasDerivAt).deriv)

/-- A local lift based at an arbitrary phase a. The quotient starts at one. -/
def localPhase (a : ℝ) (z y : ℂ) : ℝ := a + (Complex.log (y / z)).im

theorem phase_deriv (a : ℝ) {t : ℝ} (h : HasDerivAt f v t) (hz : z ≠ 0)
    (ht : f t / z ∈ slitPlane) :
    HasDerivAt (fun s => localPhase a z (f s)) (v / f t).im t := by
  have H := (deriv_im ((h.div_const z).clog_real ht)).const_add a
  rw [div_div_div_cancel_right₀ hz] at H
  exact H

theorem Jet.phase (h : Jet f z v w) (a : ℝ) (hz : z ≠ 0) :
    Jet (fun s => localPhase a z (f s)) a (v / z).im (w / z - (v / z)^2).im := by
  have ht : f 0 / z ∈ slitPlane := by rw [h.value, div_self hz]; exact one_mem_slitPlane
  have H := (h.velocity.continuousAt.div_const z).eventually (isOpen_slitPlane.mem_nhds ht)
  have he := h.regular.and H
  refine ⟨by simp [localPhase, h.value, div_self hz], he.mono fun t h' =>
    (phase_deriv a h'.1.hasDerivAt hz h'.2).differentiableAt, ?_, ?_⟩
  · simpa only [h.value] using phase_deriv a h.velocity hz ht
  · have hd := deriv_im (h.acceleration.div h.velocity (by rwa [h.value]))
    rw [h.value, h.velocity.deriv,
      show (w * z - v * v) / z ^ 2 = w / z - (v / z)^2 by field_simp] at hd
    exact hd.congr_of_eventuallyEq (he.mono fun t h' =>
      (phase_deriv a h'.1.hasDerivAt hz h'.2).deriv)

end FlagAreas.Geometry
