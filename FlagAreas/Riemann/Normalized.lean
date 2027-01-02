module

public import FlagAreas.Riemann.Hausdorff
public import FlagAreas.Riemann.Volume

/-! Identification of the normalized Hausdorff volume of the Riemannian distance. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal FlagAreas.Atlas Manifold

@[expose] public noncomputable section

namespace FlagAreas.Riemann

open FlagAreas.Normal FlagAreas.Atlas
variable {n : ℕ} {A B : Mat n} {U V : Frame n} {W : FullFlag n} {x : Space n}


open MeasureTheory Bundle
open scoped ENNReal

def hausdorff (n : ℕ) : Measure (FullFlag n) := μH[((n * (n-1) : ℕ) : ℝ)]

theorem hausdorff_finite (n : ℕ) : IsFiniteMeasure (hausdorff n) := by
  unfold hausdorff
  rw [← dimension n]
  have : IsLocallyFiniteMeasure (μH[(Module.finrank ℝ (Space n) : ℝ)] : Measure (FullFlag n)) :=
    ⟨fun x => finite_near (E := Space n) x⟩
  exact ⟨isCompact_univ.measure_lt_top⟩

theorem hausdorff_pos (n : ℕ) : 0 < hausdorff n univ := by
  unfold hausdorff
  rw [← dimension n]
  exact positive_near (E := Space n) (flag 1) univ_mem

theorem hausdorff_eq (n : ℕ) : hausdorff n = hausdorff n univ • Normal.volume n := by
  have := hausdorff_finite n
  apply volume_unique
  intro U
  let e : FullFlag n ≃ᵢ FullFlag n :=
    ⟨⟨act U,act U⁻¹,act_inv U,fun W => by simpa using act_inv U⁻¹ W⟩,isometry U⟩
  exact e.map_hausdorffMeasure _

/-- Normalized top-dimensional Hausdorff measure for the length distance
equals the pushforward of unitary Haar probability. -/
theorem normalized (n : ℕ) :
    (hausdorff n univ)⁻¹ • hausdorff n = (haar n).map flag := by
  have := hausdorff_finite n
  calc
    _ = (hausdorff n univ)⁻¹ • (hausdorff n univ • Normal.volume n) :=
      congrArg ((hausdorff n univ)⁻¹ • ·) (hausdorff_eq n)
    _ = _ := by
      rw [smul_smul,ENNReal.inv_mul_cancel (hausdorff_pos n).ne' (measure_ne_top _ _),one_smul]
      rfl


theorem green_hausdorff {u v : FullFlag n → ℝ}
    (h : Smooth (fun W => (u W : ℂ))) (k : Smooth (fun W => (v W : ℂ))) :
    (∫ W, (u W : ℂ) * k.laplacian W ∂hausdorff n) =
      -(∫ W, (inner ℝ (grad h W) (grad k W) : ℂ) ∂hausdorff n) := by
  rw [hausdorff_eq,integral_smul_measure,integral_smul_measure,integration_by_parts h k,smul_neg]

end FlagAreas.Riemann
