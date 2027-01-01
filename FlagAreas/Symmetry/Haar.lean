module

public import FlagAreas.Symmetry.Operator
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! Probability Haar measure on the diagonal torus and the vertical jumps. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Construction
open scoped NNReal Matrix.Norms.Operator BigOperators

@[expose] public noncomputable section

namespace FlagAreas.Symmetry

variable {n : ℕ} {D : Directions n} {F : Mat n → ℂ}

open FlagAreas.Uniqueness TopologicalSpace

scoped instance torusMeasurable (n : ℕ) : MeasurableSpace (Torus n) := borel _
scoped instance torusBorel (n : ℕ) : BorelSpace (Torus n) := ⟨rfl⟩

def entire (n : ℕ) : PositiveCompacts (Torus n) := ⟨⟨univ,isCompact_univ⟩,by simp⟩

def haar (n : ℕ) : Measure (Torus n) := Measure.haarMeasure (entire n)

instance : IsProbabilityMeasure (haar n) :=
  ⟨Measure.haarMeasure_self (K₀ := entire n)⟩

instance : (haar n).IsMulLeftInvariant := by unfold haar; infer_instance

theorem phase_mul (z w : Torus n) :
    phaseMatrix (z*w) = phaseMatrix z * phaseMatrix w := by
  apply Subtype.ext
  exact (Matrix.diagonal_mul_diagonal _ _).symm

theorem phase_continuous : Continuous (phaseMatrix (n := n)) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  by_cases h : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    exact continuous_subtypeVal.comp (continuous_apply i)
  · simp [Matrix.diagonal_apply_ne _ h]
    exact continuous_const

theorem diagonal_phase {U : Frame n} {v : Fin n → ℂ}
    (h : (U : Mat n) = Matrix.diagonal v) : ∃ z, U = phaseMatrix z := by
  have he := Matrix.mem_unitaryGroup_iff.mp U.property
  rw [h, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal] at he
  have hn (i : Fin n) : ‖v i‖ = 1 := by
    have hu := congrArg (fun M : Mat n => ‖M i i‖) he
    simp only [Matrix.diagonal_apply_eq, norm_mul, Matrix.one_apply_eq, norm_one] at hu
    change ‖v i‖ * ‖star (v i)‖ = 1 at hu
    rw [norm_star] at hu
    nlinarith [norm_nonneg (v i)]
  exact ⟨fun i => ⟨v i, mem_sphere_zero_iff_norm.mpr (hn i)⟩, Subtype.ext h⟩

theorem diagonal_jump (i : Fin n) (k : ℕ) (b : Bool) :
    ∃ z, jump direction_skew k 1 (i,i,b) = phaseMatrix z := by
  let t := if b then radius n k else -radius n k
  let v (j : Fin n) : ℂ := if i = j then t • ((Real.sqrt 2 : ℂ) * Complex.I) else 0
  have he : t • direction i i = Matrix.diagonal v := by
    ext j l
    simp [direction,vertical,v,Matrix.diagonal_apply,Matrix.single_apply]
    split_ifs <;> simp_all
    grind
  apply diagonal_phase (v := NormedSpace.exp v)
  change (1 : Mat n) * NormedSpace.exp (t • direction i i) = _
  rw [one_mul, he, Matrix.exp_diagonal]

theorem phase_average {g : Frame n → ℝ} (W : Frame n) (k : ℕ) (d : Choice n) :
    (∫ z, g (phaseMatrix z * leftJump direction_skew k W d) ∂haar n) =
    (∫ z, g (phaseMatrix z * leftJump horizontalDir_skew k W d) ∂haar n) := by
  obtain ⟨i,j,b⟩ := d
  by_cases h : i = j
  · subst j
    obtain ⟨w,hw⟩ := diagonal_jump i k b
    have hh : jump horizontalDir_skew k 1 (i,i,b) = (1 : Frame n) := by
      apply Subtype.ext
      simp [jump,flow,horizontalDir]
    simp only [leftJump,hw,hh,one_mul,← mul_assoc,← phase_mul]
    simp_rw [mul_comm _ w]
    exact integral_mul_left_eq_self (fun z => g (phaseMatrix z * W)) w
  · have hh : jump direction_skew k 1 (i,j,b) = jump horizontalDir_skew k 1 (i,j,b) := by
      apply Subtype.ext
      simp [jump,horizontalDir,h]
    simp only [leftJump,hh]

end FlagAreas.Symmetry
