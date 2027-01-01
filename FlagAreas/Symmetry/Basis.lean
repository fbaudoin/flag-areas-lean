module

public import FlagAreas.Uniqueness.Translation

/-! Rotating the trace basis by the adjoint action. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Construction
open scoped NNReal Matrix.Norms.Operator BigOperators

@[expose] public noncomputable section

namespace FlagAreas.Symmetry

variable {n : ℕ} {D : Directions n} {F : Mat n → ℂ}

def rotate (W : Frame n) : Mat n →ₗ[ℝ] Mat n where
  toFun A := (W : Mat n)ᴴ * A * W
  map_add' _ _ := by simp [mul_add, add_mul]
  map_smul' _ _ := by simp

theorem rotate_skew (W : Frame n) {A : Mat n} (h : Skew A) : Skew (rotate W A) := by
  change ((W : Mat n)ᴴ * A * (W : Mat n))ᴴ = -((W : Mat n)ᴴ * A * (W : Mat n))
  simp [conjTranspose_mul, show Aᴴ = -A from h, mul_assoc]

theorem rotate_pair (W : Frame n) (A B : Mat n) :
    metric (rotate W A) B = metric ((W : Mat n) * B * (W : Mat n)ᴴ) A := by
  unfold metric
  change -((((W : Mat n)ᴴ * A * W) * B).trace.re) / 2 = _
  rw [mul_assoc _ (W : Mat n) B, Matrix.trace_mul_comm]
  simp only [mul_assoc]

theorem reconstruct (W : Frame n) {B : Mat n} (h : Skew B) :
    (∑ i, ∑ j, metric (rotate W (direction i j)) B • rotate W (direction i j)) = B := by
  have hb : Skew ((W : Mat n) * B * (W : Mat n)ᴴ) := by
    unfold Skew
    simp [conjTranspose_mul, show Bᴴ = -B from h, mul_assoc]
  simp_rw [rotate_pair, ← map_smul, ← map_sum]
  change rotate W (combine _) = _
  rw [expansion hb]
  have hw : (W : Mat n)ᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp W.property
  change (W : Mat n)ᴴ * ((W : Mat n) * B * (W : Mat n)ᴴ) * W = _
  simp [mul_assoc, hw, ← mul_assoc (W : Mat n)ᴴ (W : Mat n)]

def second (F : Mat n → ℂ) (hF : ContDiff ℝ 2 F) (M : Mat n) :
    Mat n →ₗ[ℝ] Mat n →ₗ[ℝ] ℂ where
  toFun A :=
    { toFun := fun B => along B (along A F) M
      map_add' := fun B C => by simp [along, mul_add]
      map_smul' := fun c B => by simp [along] }
  map_add' A B := by
    have H : along (A+B) F = along A F + along B F := by
      ext1 X
      simp [along,mul_add]
    have ha := (along_contDiff hF A).differentiable (by norm_num) M
    have hb := (along_contDiff hF B).differentiable (by norm_num) M
    ext1 C
    change along C (along (A+B) F) M = along C (along A F) M + along C (along B F) M
    rw [H]
    exact congrArg (fun L : Mat n →L[ℝ] ℂ => L (M * C)) (fderiv_add ha hb)
  map_smul' c A := by
    have H : along (c • A) F = c • along A F := by
      ext1 X
      simp [along]
    have ha := (along_contDiff hF A).differentiable (by norm_num) M
    ext1 C
    change along C (along (c • A) F) M = c • along C (along A F) M
    rw [H]
    exact congrArg (fun L : Mat n →L[ℝ] ℂ => L (M * C)) (fderiv_const_smul ha c)

theorem rotate_sum (W : Frame n) (B : Mat n →ₗ[ℝ] Mat n →ₗ[ℝ] ℂ) :
    (∑ i, ∑ j, B (rotate W (direction i j)) (rotate W (direction i j))) =
      ∑ i, ∑ j, B (direction i j) (direction i j) := by
  let R (p : Fin n × Fin n) := rotate W (direction p.1 p.2)
  let A (p : Fin n × Fin n) := direction p.1 p.2
  have he (p : Fin n × Fin n) :
      B (R p) (R p) = ∑ q, metric (R p) (A q) • B (R p) (A q) := by
    have hu : (∑ q, metric (R p) (A q) • A q) = R p := by
      rw [Fintype.sum_prod_type]
      exact expansion (rotate_skew W (direction_skew p.1 p.2))
    exact (congrArg (B (R p)) hu).symm.trans (by simp)
  have he' (q : Fin n × Fin n) :
      (∑ p, metric (R p) (A q) • B (R p) (A q)) = B (A q) (A q) := by
    have hu : (∑ p, metric (R p) (A q) • R p) = A q := by
      rw [Fintype.sum_prod_type]
      exact reconstruct W (direction_skew _ _)
    have h := congrArg (fun X => B X (A q)) hu
    simpa using h
  have H : (∑ p, B (R p) (R p)) = ∑ q, B (A q) (A q) := by
    simp_rw [he]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => he' q
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at H
  exact H

end FlagAreas.Symmetry
