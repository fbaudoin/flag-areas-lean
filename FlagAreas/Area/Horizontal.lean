module

public import FlagAreas.Area.Error

/-! The two-point error has zero drift and zero first-order noise
on the diagonal of the horizontal frame process. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Area

variable {n : ℕ} (a : ℝ)

theorem acceleration_sum (V : Frame n) (r j : Fin n) :
    ∑ i, ∑ l, ((((horizontalDir i l)^2) j j).im + (1-2*a) * (
      (entry (V r) j (horizontalDir i l) / V r j)^2).im) = 0 := by
  have H := horizontal_mul (V r) (V r) j j
  simp only [ite_true, horizontalNoise, ← sq] at H
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.im_sum, div_pow, ← Finset.sum_div, H,
    zero_div, ← Matrix.sum_apply, sum_horizontal_sq]
  simp

theorem error_second (V : Frame n) (r j : Fin n) {δ : ℝ} (hd : 0 < δ)
    (c : Coeff) (i l : Fin n) :
    deriv (deriv (fun s => weighted (error a r j δ hd)
      (param (V,c), flow V (horizontalDir i l) s))) 0 =
      (↑(2 * c.1.val * ((1 - cutoff δ hd (V r j)) * ((((horizontalDir i l)^2) j j).im + (1-2*a) * (
        (entry (V r) j (horizontalDir i l) / V r j)^2).im))) : ℂ) := by
  have H := error_jet a V _ r j (horizontalDir_horizontal i l) hd
  have H' := ((H.scale (2 * c.1.val)).add (H.sq_zero.scale c.2.val)).toComplex.acceleration.deriv
  simp only [mul_zero, add_zero] at H'
  exact H'

theorem error_drift (r j : Fin n) {δ : ℝ} (hd : 0 < δ) (V : Frame n) (c : Coeff) :
    matrixDrift horizontalDir (error a r j δ hd) (V,c) V = 0 := by
  simp only [matrixDrift, matrixOperator, error_second, ← Complex.ofReal_sum,
    ← Finset.mul_sum, acceleration_sum, mul_zero, Complex.ofReal_zero, zero_div]

theorem error_vanish {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n}
    (p : ContinuousFrame P ℱ U) (problem : MatrixProblem horizontalDir P ℱ U)
    (r j : Fin n) {δ : ℝ} (hd : 0 < δ) {T : ℝ} (M : Mesh T) (ht : 0 ≤ T) :
    TendstoInMeasure P (meshSum (view (error a r j δ hd)) U M) atTop (fun _ => 0) := by
  have h := matrix_flat (error_smooth a r j hd) (error_self a r j hd) (error_drift a r j hd) p problem
  have hc : CompactSpace (Frame n) := inferInstance
  exact @Flat.vanish (Frame n) Ω _ hc _ P _ ℱ U T _ _ h M ht

end FlagAreas.Area
