module

public import FlagAreas.Area.Horizontal
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! The vertical part of the frame noise contributes only a bounded
second moment to the difference between winding and area. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Area

variable {n : ℕ}

def speed (i j : Fin n) : ℝ := if i = j then Real.sqrt 2 else 0

theorem vertical_entry (V : Frame n) (i r j : Fin n) (s : ℝ) :
    flow V (vertical i) s r j = V r j * cexp (↑(s * speed i j) * I) := by
  let d (k : Fin n) := (↑(s * speed i k) : ℂ) * I
  have he : s • vertical i = Matrix.diagonal d := by
    ext k l
    by_cases h : k = l
    · subst l
      by_cases h' : i = k
      · subst k
        simp [vertical, d, speed, Complex.real_smul, mul_assoc]
      · simp [vertical, d, speed, h']
    · simp [vertical, h, Matrix.single_apply]
      intro h₁ h₂; exact (h (h₁.symm.trans h₂)).elim
  rw [flow, he, Matrix.exp_diagonal, Matrix.mul_diagonal, Pi.coe_exp, Complex.exp_eq_exp_ℂ]

theorem kernel_rotation (a b : ℝ) :
    ∀ᶠ s : ℝ in 𝓝 0,
      let z := cexp (↑(s*b) * I)
      kernel a (z,z) = s*b := by
  let f (s : ℝ) := cexp (↑(s*b) * I)
  have hc : Continuous f := by unfold f; fun_prop
  have ht := (hc.prodMk hc).tendsto 0
  simp only [f, zero_mul, ofReal_zero, exp_zero] at ht
  have h : Tendsto (fun s : ℝ => s*b) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_id.mul (continuous_const (y := b))).tendsto 0
  filter_upwards [ht.eventually (kernel_local a),
    h.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)] with s hs h'
  dsimp only
  rw [hs, raw, Complex.log_exp (by simpa using h'.1) (by simpa using h'.2.le),
    div_self (Complex.exp_ne_zero _), mul_comm (conj _), Complex.mul_conj]
  simp

theorem error_vertical (a : ℝ) (V : Frame n) (r j i : Fin n) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ s in 𝓝 0, error a r j δ hd (V,flow V (vertical i) s) =
      (1 - cutoff δ hd (V r j)) * (s * speed i j) := by
  by_cases hv : V r j = 0
  · simp [error, hv, (cutoff δ hd).eventuallyEq_one.self_of_nhds]
  filter_upwards [kernel_rotation a (speed i j)] with s hs
  simp only [error, overlap_flow, vertical_entry, mul_div_cancel_left₀ _ hv]
  simpa using hs |> congrArg (fun x => (1 - cutoff δ hd (V r j)) * x)

theorem vertical_second (a x : ℝ) (V : Frame n) (r j i : Fin n) {δ : ℝ} (hd : 0 < δ)
    (c : Coeff) :
    deriv (deriv (fun s => weighted (fun p => x * error a r j δ hd p)
      (param (V,c), flow V (vertical i) s))) 0 =
      (Complex.ofReal (c.2.val * (2 * (x * (1 - cutoff δ hd (V r j)) * speed i j)^2)) : ℂ) := by
  let d := x * (1 - cutoff δ hd (V r j)) * speed i j
  have H : Jet (fun s : ℝ => d * s) 0 d 0 := by
    have HD (t : ℝ) : HasDerivAt (fun s : ℝ => d*s) d t := by
      simpa using! (hasDerivAt_id' t).const_mul d
    refine ⟨mul_zero _, Eventually.of_forall fun t => (HD t).differentiableAt, HD 0, ?_⟩
    rw [show deriv (fun s : ℝ => d * s) = fun _ => d from funext fun t => (HD t).deriv]
    exact hasDerivAt_const _ _
  have K : Jet (fun s : ℝ => (d * s)^2) 0 0 (2*d^2) := by
    have HD (t : ℝ) : HasDerivAt (fun s : ℝ => (d*s)^2) (2*d^2*t) t := by
      convert ((hasDerivAt_id' t).const_mul d).pow 2 using 1
      norm_num
      ring
    refine ⟨by simp, Eventually.of_forall fun t => (HD t).differentiableAt, by simpa using HD 0, ?_⟩
    rw [show deriv (fun s : ℝ => (d*s)^2) = fun t => 2*d^2*t from funext fun t => (HD t).deriv]
    simpa using! (hasDerivAt_id' (0 : ℝ)).const_mul (2*d^2)
  have L := ((H.scale (2*c.1.val)).add (K.scale c.2.val)).toComplex
  have he : (fun s => weighted (fun p => x * error a r j δ hd p)
      (param (V,c), flow V (vertical i) s)) =ᶠ[𝓝 0]
      (fun s : ℝ => (Complex.ofReal (2*c.1.val * (d*s) + c.2.val * (d*s)^2) : ℂ)) := by
    filter_upwards [error_vertical a V r j i hd] with s hs
    simp only [weighted, param, hs, d]
    push_cast
    ring
  simpa only [mul_zero, zero_add] using (L.congr he).acceleration.deriv

theorem scaled_second (a x : ℝ) (V : Frame n) (r j : Fin n) {δ : ℝ} (hd : 0 < δ)
    (c : Coeff) (i l : Fin n) :
    deriv (deriv (fun s => weighted (fun p => x * error a r j δ hd p)
      (param (V,c), flow V (horizontalDir i l) s))) 0 =
      (↑(2 * c.1.val * (x * ((1 - cutoff δ hd (V r j)) * ((((horizontalDir i l)^2) j j).im + (1-2*a) * (
        (entry (V r) j (horizontalDir i l) / V r j)^2).im)))) : ℂ) := by
  have H := (error_jet a V _ r j (horizontalDir_horizontal i l) hd).scale x
  simp only [mul_zero] at H
  have H' := ((H.scale (2 * c.1.val)).add (H.sq_zero.scale c.2.val)).toComplex.acceleration.deriv
  simp only [mul_zero, add_zero] at H'
  exact H'

theorem scaled_drift (a x : ℝ) (r j : Fin n) {δ : ℝ} (hd : 0 < δ) (V : Frame n) (c : Coeff) :
    matrixDrift horizontalDir (fun p => x * error a r j δ hd p) (V,c) V = 0 := by
  simp only [matrixDrift, matrixOperator, scaled_second, ← Complex.ofReal_sum,
    ← Finset.mul_sum, acceleration_sum, mul_zero, Complex.ofReal_zero, zero_div]

theorem operator_split (V : Frame n) (F : Mat n → ℂ) :
    matrixOperator direction F V = matrixOperator horizontalDir F V +
      (∑ i, deriv (deriv (fun s => F (flow V (vertical i) s))) 0) / 2 := by
  rw [matrixOperator, matrixOperator, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add (Finset.univ) (fun l =>
      deriv (deriv (fun s => F (flow V (horizontalDir i l) s))) 0) (Finset.mem_univ i)]
  have he : (fun s => F (flow V (horizontalDir i i) s)) = fun _ => F V := by
    funext s
    simp [flow, horizontalDir]
  rw [he]
  simp only [deriv_const', add_zero, show direction i i = vertical i by simp [direction]]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [horizontalDir, ite_eq_right (Ne.symm (Finset.mem_erase.mp hl).1)]

theorem full_drift (a x : ℝ) (r j : Fin n) {δ : ℝ} (hd : 0 < δ) (V : Frame n) (c : Coeff) :
    ‖matrixDrift direction (fun p => x * error a r j δ hd p) (V,c) V‖ ≤ 2*x^2 := by
  let d := x * (1 - cutoff δ hd (V r j))
  have H := scaled_drift a x r j hd V c
  unfold matrixDrift at *
  rw [operator_split, H, zero_add]
  simp_rw [vertical_second]
  rw [Finset.sum_eq_single j]
  · have he : c.2.val * (2 * (d * speed j j)^2) = 2 * (2 * c.2.val * d^2) := by
      rw [mul_pow, speed, ite_eq_left rfl, Real.sq_sqrt (by norm_num)]
      ring
    change ‖Complex.ofReal (c.2.val * (2 * (d * speed j j)^2)) / 2‖ ≤ _
    rw [he, ofReal_mul, ofReal_ofNat, mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0),
      norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := c.2.property.1; positivity)]
    have hb : (1 - cutoff δ hd (V r j))^2 ≤ 1 := by
      have h₁ := (cutoff δ hd).nonneg' (V r j)
      have h₂ : cutoff δ hd (V r j) ≤ 1 := (cutoff δ hd).le_one
      nlinarith
    have H' : d^2 ≤ x^2 := by
      rw [show d = _ from rfl, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) hb
    exact mul_le_mul (by linarith [c.2.property.2] : 2*c.2.val ≤ 2) H' (sq_nonneg _) (by norm_num)
  · intro i _ hi
    simp [speed, hi]
  · simp


theorem error_tail {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n}
    (p : ContinuousFrame P ℱ U) (problem : MatrixProblem direction P ℱ U)
    (a x : ℝ) (r j : Fin n) {δ : ℝ} (hd : 0 < δ) {T : ℝ} (M : Mesh T) (ht : 0 ≤ T)
    {ε η : ℝ} (hε : 0 < ε) (hη : 2*x^2*T < η * (min ε 1)^2) :
    ∀ᶠ N in atTop, P.real {ω | ε ≤ ‖x * meshSum (view (error a r j δ hd)) U M N ω‖} < η := by
  let f (z : Mat n × Mat n) := x * error a r j δ hd z
  have hf : ContDiff ℝ 2 f := contDiff_const.mul (error_smooth a r j hd)
  have hz (V : Frame n) : f (V,V) = 0 := by simp [f, error_self]
  have h := matrix_controlled hf hz p problem
  have hc : CompactSpace (Frame n) := inferInstance
  have H := @Controlled.tail (Frame n) Ω _ hc _ P _ ℱ U T _ _ h M ht _ (by positivity : 0 ≤ 2*x^2) (full_drift a x r j hd) ε η hε hη
  simpa only [meshSum, increments, view, f, Finset.mul_sum] using H

end FlagAreas.Area
