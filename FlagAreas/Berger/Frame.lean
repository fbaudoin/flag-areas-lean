module

public import FlagAreas.MatrixLimit
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! Turning a column diffusion into a row diffusion. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Berger

variable {n : ℕ}

abbrev flipFrame (U : Frame n) : Frame n := Matrix.UnitaryGroup.transpose U

def move (U : Frame n) (H : Mat n) : Mat n := star (U : Mat n) * Hᵀ * (U : Mat n)

def moving (D : Directions n) (U : Frame n) : Directions n := fun i j => move U (D i j)

theorem flip_flip (U : Frame n) : flipFrame (flipFrame U) = U := rfl

theorem flip_smooth : ContDiff ℝ 2 (fun M : Mat n => Mᵀ) :=
  (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℂ).toLinearMap.toContinuousLinearMap.contDiff

theorem move_mul (U : Frame n) (H : Mat n) :
    (U : Mat n) * move U H = Hᵀ * (U : Mat n) := by
  rw [move,← mul_assoc,← mul_assoc,Matrix.mem_unitaryGroup_iff.mp U.property,one_mul]

theorem move_flow (U : Frame n) (H : Mat n) (s : ℝ) :
    flow U (move U H) s = (flow (flipFrame U) H s)ᵀ := by
  let V : (Mat n)ˣ := ⟨U,star (U : Mat n),U.property.2,U.property.1⟩
  have he : NormedSpace.exp (s • move U H) =
      star (U : Mat n) * NormedSpace.exp (s • Hᵀ) * (U : Mat n) := by
    rw [move,← Matrix.smul_mul,← Matrix.mul_smul]
    exact Matrix.exp_units_conj' V _
  rw [flow,he,← mul_assoc,← mul_assoc,Matrix.mem_unitaryGroup_iff.mp U.property,one_mul,
    flow,transpose_mul,← Matrix.exp_transpose,transpose_smul]
  rfl

theorem move_operator (D : Directions n) (F : Mat n → ℂ) (V : Frame n) :
    matrixOperator (moving D (flipFrame V)) F (flipFrame V) =
      matrixOperator D (fun M => F Mᵀ) V := by
  unfold matrixOperator moving
  simp_rw [move_flow,flip_flip]

theorem move_entry (U : Frame n) (r j : Fin n) (H : Mat n) :
    entry (U r) j (move U H) = entry (flipFrame U j) r H := by
  change ((U : Mat n) * move U H) r j = _
  rw [move_mul,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem move_sq (U : Frame n) (H : Mat n) : (move U H)^2 = move U (H^2) := by
  rw [sq,move,move,transpose_pow,sq]
  simp only [mul_assoc]
  have h := Matrix.mem_unitaryGroup_iff.mp U.property
  rw [← mul_assoc (U : Mat n) (star _),h,one_mul]

theorem moving_drift (D : Directions n) (U : Frame n) (r j : Fin n) :
    (matrixData (moving D U) (U r)).drift j =
      (matrixData D (flipFrame U j)).drift r := by
  simp only [matrixData,moving,move_sq,map_sum,move_entry]

end FlagAreas.Berger
