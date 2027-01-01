module

public import FlagAreas.Geometry.Section
public import Mathlib.Analysis.Complex.Circle

/-! The diagonal torus action and the affine trivialization from §4.1. -/

open Matrix Complex
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Geometry

variable {n : ℕ} {r : Fin n}

abbrev Torus (n : ℕ) := Fin n → Circle

def phaseMatrix (z : Torus n) : Frame n :=
  ⟨Matrix.diagonal (fun j => (z j : ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    simp [Complex.mul_conj]⟩

theorem rotate_entry (U : Frame n) (z : Torus n) (i j : Fin n) :
    (U * phaseMatrix z) i j = U i j * z j :=
  Matrix.mul_diagonal _ _ i j

theorem samePhases_iff (U V : Frame n) :
    SamePhases U V ↔ ∃ z : Torus n, V = U * phaseMatrix z := by
  constructor
  · rintro ⟨d, hn, hd⟩
    refine ⟨fun j => ⟨d j, mem_sphere_zero_iff_norm.mpr (hn j)⟩, ?_⟩
    apply Matrix.UnitaryGroup.ext
    intro i j
    exact (hd i j).trans (rotate_entry U (fun j => ⟨d j, mem_sphere_zero_iff_norm.mpr (hn j)⟩) i j).symm
  · rintro ⟨z, rfl⟩
    exact ⟨fun j => z j, fun j => Circle.norm_coe _, rotate_entry U z⟩

theorem phaseMatrix_injective : Function.Injective (phaseMatrix (n := n)) := by
  intro z w he
  funext j
  apply Circle.ext
  have H := congrArg (fun U : Frame n => U j j) he
  simpa [phaseMatrix] using H

theorem rotate_free (U : Frame n) (z w : Torus n)
    (h : U * phaseMatrix z = U * phaseMatrix w) : z = w :=
  phaseMatrix_injective (mul_left_cancel h)

abbrev OpenFrame (r : Fin n) := {U : Frame n // InChart U r}
abbrev Affine (r : Fin n) := {Z : Matrix (Fin n) (Fin n) ℂ // AffineImage r Z}

def phases (U : OpenFrame r) : Torus n := fun j =>
  ⟨U.val r j / ‖U.val r j‖, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (U.property j))])⟩

def recover (Z : Affine r) (z : Torus n) : OpenFrame r :=
  ⟨Z.property.frame * phaseMatrix z, fun j => by
    rw [rotate_entry]
    exact mul_ne_zero (Z.property.frame_inChart j) (Circle.coe_ne_zero _)⟩

theorem chart_recover (Z : Affine r) (z : Torus n) :
    chart (recover Z z).val r = Z.val := by
  have h := (samePhases_iff Z.property.frame (recover Z z).val).mpr ⟨z, rfl⟩
  exact (h.chart_eq r).symm.trans Z.property.chart_frame

theorem phases_recover (Z : Affine r) (z : Torus n) : phases (recover Z z) = z := by
  funext j
  apply Circle.ext
  change (Z.property.frame * phaseMatrix z) r j /
    ↑‖(Z.property.frame * phaseMatrix z) r j‖ = (z j : ℂ)
  have hp := Z.property.length_pos j
  have hn : (colLength Z.val j : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  rw [rotate_entry, Z.property.frame_pivot, norm_mul, Circle.norm_coe, mul_one, norm_div,
    norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  push_cast
  field_simp

theorem recover_chart (U : OpenFrame r) :
    recover ⟨chart U.val r, chart_image U.val U.property⟩ (phases U) = U := by
  let Z : Affine r := ⟨chart U.val r, chart_image U.val U.property⟩
  have same := (chart_eq_iff Z.property.frame_inChart U.property).mp Z.property.chart_frame
  obtain ⟨z, hz⟩ := (samePhases_iff _ _).mp same
  have eq : U = recover Z z := Subtype.ext hz
  have H : phases U = z := by rw [eq, phases_recover]
  rw [H]
  exact eq.symm

/-- Set-theoretic trivialization with phases in the circle, not chosen
real arguments. The latter require a path lift. -/
def trivialization (r : Fin n) : OpenFrame r ≃ Affine r × Torus n where
  toFun U := (⟨chart U.val r, chart_image U.val U.property⟩, phases U)
  invFun p := recover p.1 p.2
  left_inv := recover_chart
  right_inv p := Prod.ext (Subtype.ext (chart_recover p.1 p.2)) (phases_recover p.1 p.2)

theorem continuous_entry (r i j : Fin n) :
    Continuous (fun U : OpenFrame r => U.val i j) := by
  have H : Continuous (fun U : OpenFrame r => (U.val : Matrix (Fin n) (Fin n) ℂ)) :=
    continuous_subtypeVal.comp (continuous_subtypeVal (p := fun U : Frame n => InChart U r))
  exact H.matrix_elem i j

theorem continuous_chart (r : Fin n) :
    Continuous (fun U : OpenFrame r => chart U.val r) := by
  apply continuous_matrix
  intro i j
  exact (continuous_entry r i j).div (continuous_entry r r j) (fun U => U.property j)

theorem continuous_phases (r : Fin n) : Continuous (phases (r := r)) := by
  apply continuous_pi
  intro j
  exact Continuous.subtype_mk ((continuous_entry r r j).div
    (Complex.continuous_ofReal.comp (continuous_entry r r j).norm)
    (fun U => ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (U.property j)))) _

theorem continuous_recover (r : Fin n) :
    Continuous (fun p : Affine r × Torus n => recover p.1 p.2) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  change Continuous (fun p : Affine r × Torus n => (p.1.property.frame * phaseMatrix p.2) i j)
  simp_rw [rotate_entry]
  have hz : Continuous (fun p : Affine r × Torus n => p.1.val) :=
    continuous_subtypeVal.comp (continuous_fst (Y := Torus n) (X := Affine r))
  have hc (k : Fin n) : Continuous (fun p : Affine r × Torus n => p.1.val k j) :=
    hz.matrix_elem k j
  have hl : Continuous (fun p : Affine r × Torus n => colLength p.1.val j) := by
    exact (continuous_finsetSum _ fun k _ => (hc k).norm.pow 2).sqrt
  exact ((hc i).div (Complex.continuous_ofReal.comp hl)
    (fun p => ofReal_ne_zero.mpr (p.1.property.length_pos j).ne')).mul
      (continuous_subtypeVal.comp ((continuous_apply j).comp continuous_snd))

/-- The torus coordinates and their inverse are continuous in the
subspace topologies inherited from matrices. -/
def chartHomeomorph (r : Fin n) : OpenFrame r ≃ₜ Affine r × Torus n where
  toEquiv := trivialization r
  continuous_toFun := ((continuous_chart r).subtype_mk _).prodMk (continuous_phases r)
  continuous_invFun := continuous_recover r

end FlagAreas.Geometry
