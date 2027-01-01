module

public import FlagAreas.Symmetry.Basis
public import FlagAreas.Geometry.Torus

/-! Equivariance of the two matrix generators under the diagonal torus. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Construction
open scoped NNReal Matrix.Norms.Operator BigOperators

@[expose] public noncomputable section

namespace FlagAreas.Symmetry

variable {n : ℕ} {D : Directions n} {F : Mat n → ℂ}

open FlagAreas.Uniqueness

theorem along_translate (hF : Differentiable ℝ F) (W : Frame n) (A : Mat n) :
    along A (translate F W) = translate (along (rotate W A) F) W := by
  let R : Mat n →L[ℝ] Mat n := (ContinuousLinearMap.mul ℝ (Mat n)).flip W
  funext M
  have he := ((hF (R M)).hasFDerivAt.comp M R.hasFDerivAt).fderiv
  have h := congrArg (fun L : Mat n →L[ℝ] ℂ => L (M * A)) he
  change along A (translate F W) M = fderiv ℝ F (M * W) (M * (W : Mat n) * rotate W A)
  have hw : (W : Mat n) * (W : Mat n)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp W.property
  have hu : M * (W : Mat n) * rotate W A = M * A * W := by
    change M * (W : Mat n) * ((W : Mat n)ᴴ * A * (W : Mat n)) = _
    rw [← mul_assoc, ← mul_assoc, mul_assoc M (W : Mat n) (W : Mat n)ᴴ, hw, mul_one]
  rw [hu]
  exact h

theorem operator_rotate (hF : ContDiff ℝ 2 F) (D : Directions n) (U W : Frame n) :
    matrixOperator D (translate F W) U =
      (∑ i, ∑ j, second F hF (↑(U * W) : Mat n)
        (rotate W (D i j)) (rotate W (D i j)))/2 := by
  rw [matrixOperator_eq D (translate_smooth hF W)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [along_translate (hF.differentiable (by norm_num)),
    along_translate ((along_contDiff hF _).differentiable (by norm_num))]
  rfl

theorem full_translate (hF : ContDiff ℝ 2 F) (U W : Frame n) :
    matrixOperator direction (translate F W) U = matrixOperator direction F (U * W) := by
  rw [operator_rotate hF, rotate_sum, matrixOperator_eq direction hF]
  rfl

theorem vertical_comm (z : Torus n) (i : Fin n) :
    (phaseMatrix z : Mat n) * vertical i = vertical i * (phaseMatrix z : Mat n) := by
  change Matrix.diagonal _ * _ = _ * Matrix.diagonal _
  ext j k
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
    · simp [Matrix.mul_diagonal, vertical, hk, Ne.symm hk]
  · simp [Matrix.diagonal_mul, Matrix.mul_diagonal, vertical, Ne.symm hj]

theorem rotate_vertical (z : Torus n) (i : Fin n) :
    rotate (phaseMatrix z) (direction i i) = direction i i := by
  have hw : (phaseMatrix z : Mat n)ᴴ * (phaseMatrix z : Mat n) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (phaseMatrix z).property
  rw [show direction i i = vertical i by simp [direction]]
  change (phaseMatrix z : Mat n)ᴴ * vertical i * (phaseMatrix z : Mat n) = _
  rw [mul_assoc, ← vertical_comm, ← mul_assoc, hw, one_mul]

theorem horizontal_rotate_sum (z : Torus n) (B : Mat n →ₗ[ℝ] Mat n →ₗ[ℝ] ℂ) :
    (∑ i, ∑ j, B (rotate (phaseMatrix z) (horizontalDir i j))
      (rotate (phaseMatrix z) (horizontalDir i j))) =
      ∑ i, ∑ j, B (horizontalDir i j) (horizontalDir i j) := by
  have he (i j : Fin n) : B (rotate (phaseMatrix z) (horizontalDir i j))
      (rotate (phaseMatrix z) (horizontalDir i j)) = if i = j then 0 else
        B (rotate (phaseMatrix z) (direction i j)) (rotate (phaseMatrix z) (direction i j)) := by
    by_cases h : i = j <;> simp [horizontalDir,h]
  have hf (i j : Fin n) : B (horizontalDir i j) (horizontalDir i j) =
      if i = j then 0 else B (direction i j) (direction i j) := by
    by_cases h : i = j <;> simp [horizontalDir,h]
  simp_rw [he,hf]
  rw [offDiagonal_sum, offDiagonal_sum, rotate_sum]
  simp_rw [rotate_vertical]

theorem horizontal_translate (hF : ContDiff ℝ 2 F) (U : Frame n) (z : Torus n) :
    matrixOperator horizontalDir (translate F (phaseMatrix z)) U =
      matrixOperator horizontalDir F (U * phaseMatrix z) := by
  rw [operator_rotate hF, horizontal_rotate_sum, matrixOperator_eq horizontalDir hF]
  rfl

end FlagAreas.Symmetry
