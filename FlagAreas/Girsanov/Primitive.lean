module

public import FlagAreas.Girsanov.Grid

/-! Adapted continuous primitives on the original filtration, without completion. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Girsanov

open Driver Rotate ProbabilityTheory

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {R : ℝ → Ω → Rotate.Vector n} {u : Rotate.Vector n}

variable {x : Ω} {g : Rotate.Vector n → ℝ}

omit m in
theorem riemann_shift (hc : ContinuousOn (fun t => R t x) (Ici 0))
    (hg : Continuous g) (hs : 0 ≤ s) (ht : 0 ≤ T) (M : Mesh T) :
    Tendsto (fun N => accum g R s M N (M.size N) x) atTop
      (𝓝 (∫ v in s..T+s, g (R v x))) := by
  let f (v : ℝ) := g (R (max (v+s) 0) x)
  have hf : Continuous f := hg.comp (hc.comp_continuous (by fun_prop)
    (fun _ => le_max_right _ _))
  have E : (∫ v in (0:ℝ)..T, f v) = ∫ v in s..T+s, g (R v x) := by
    have H := intervalIntegral.integral_comp_add_right (a := 0) (b := T) (f := fun v => g (R v x)) s
    rw [zero_add] at H
    rw [← H]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le ht] at hv
    simp [f,max_eq_left (add_nonneg hv.1 hs)]
  rw [← E]
  apply (Driver.riemann hf ht M).congr
  intro N
  exact Finset.sum_congr rfl fun i _ => by simp [f,max_eq_left (add_nonneg (M.nonneg ht N i) hs)]

def primitive (g : Rotate.Vector n → ℝ) (R : ℝ → Ω → Rotate.Vector n) (t : ℝ) (x : Ω) :=
  limsup (fun N => accum g R 0 (Mesh.uniform t) N N x) atTop

omit m in
theorem primitive_eq (hc : ContinuousOn (fun t => R t x) (Ici 0))
    (hg : Continuous g) (ht : 0 ≤ t) :
    primitive g R t x = ∫ v in (0:ℝ)..t, g (R v x) := by
  simpa only [add_zero,primitive,Mesh.uniform] using (riemann_shift hc hg le_rfl ht (Mesh.uniform t)).limsup_eq

omit [IsProbabilityMeasure P] in
theorem primitive_meas (h : Observed ℱ R) (hg : Continuous g) (ht : 0 ≤ t) :
    Measurable[ℱ t.toNNReal] (primitive g R t) := by
  let _ := ℱ t.toNNReal
  apply Measurable.limsup
  intro N
  have H := accum_meas (m := m) h le_rfl ht (Mesh.uniform t) N N hg
  rw [add_zero] at H
  exact H.mono (ℱ.mono (Real.toNNReal_mono ((Mesh.uniform t).bound ht N))) le_rfl

omit m in
theorem primitive_cont (hc : ContinuousOn (fun t => R t x) (Ici 0))
    (hg : Continuous g) : ContinuousOn (fun t => primitive g R t x) (Ici 0) := by
  let f (v : ℝ) := g (R (max v 0) x)
  have hf : Continuous f := hg.comp (hc.comp_continuous (by fun_prop)
    (fun _ => le_max_right _ _))
  have H : Continuous (fun t => ∫ v in (0:ℝ)..t, f v) :=
    continuous_iff_continuousAt.mpr fun t =>
      (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (0:ℝ) t)
        (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).continuousAt
  refine H.continuousOn.congr fun t ht => ?_
  rw [primitive_eq hc hg ht]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le ht] at hv
  simp [f,max_eq_left hv.1]

end FlagAreas.Girsanov
