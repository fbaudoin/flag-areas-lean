module

public import FlagAreas.Unitary.Distance
public import FlagAreas.Riemann.Normalized

/-! Identification of the normalized volume of the bi-invariant length metric. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal FlagAreas.Atlas Manifold

@[expose] public noncomputable section

namespace FlagAreas.Unitary

variable {n : ℕ} {A B : Mat n} {U V : Frame n}
open Atlas (straighten patch straighten_skew straighten_smooth straighten_deriv
  patch_apply straighten_zero inverse_smooth inverse_zero origin_target origin)

variable {x : Lie n}

local notation "I" => 𝓘(ℝ, Lie n)
local notation "J" => 𝓘(ℝ, Mat n)
attribute [local instance high] Riemann.matrixTopology

open Bundle MeasureTheory Manifold
open scoped ENNReal
attribute [local instance] tanNormable

attribute [local instance high] lengthMetric lengthPseudo lengthEDist
attribute [local instance] lengthSpace


def hausdorff (n : ℕ) : Measure (Frame n) := μH[((n ^ 2 : ℕ) : ℝ)]

theorem hausdorff_finite (n : ℕ) : IsFiniteMeasure (hausdorff n) := by
  unfold hausdorff
  rw [← dimension n]
  have : IsLocallyFiniteMeasure (μH[(Module.finrank ℝ (Lie n) : ℝ)] : Measure (Frame n)) :=
    ⟨fun x => Riemann.finite_near (E := Lie n) x⟩
  exact ⟨isCompact_univ.measure_lt_top⟩

theorem hausdorff_pos (n : ℕ) : 0 < hausdorff n univ := by
  unfold hausdorff
  rw [← dimension n]
  exact Riemann.positive_near (E := Lie n) (1 : Frame n) univ_mem

theorem hausdorff_eq (n : ℕ) : hausdorff n = hausdorff n univ • Normal.haar n := by
  have := hausdorff_finite n
  have : (hausdorff n).IsMulLeftInvariant := by
    constructor
    intro U
    let e : Frame n ≃ᵢ Frame n :=
      ⟨⟨left U,left U⁻¹,inv_mul_cancel_left U,mul_inv_cancel_left U⟩,isometry U⟩
    exact e.map_hausdorffMeasure _
  have E := Measure.isMulLeftInvariant_eq_smul (hausdorff n) (Normal.haar n)
  have he := congrArg (fun μ : Measure (Frame n) => μ univ) E
  simp at he
  rw [he]
  exact E

theorem normalized (n : ℕ) : (hausdorff n univ)⁻¹ • hausdorff n = Normal.haar n := by
  have := hausdorff_finite n
  calc
    _ = (hausdorff n univ)⁻¹ • (hausdorff n univ • Normal.haar n) :=
      congrArg ((hausdorff n univ)⁻¹ • ·) (hausdorff_eq n)
    _ = _ := by
      rw [smul_smul,ENNReal.inv_mul_cancel (hausdorff_pos n).ne' (measure_ne_top _ _),one_smul]


theorem projection_volume (n : ℕ) :
    ((hausdorff n univ)⁻¹ • hausdorff n).map flag =
      (Riemann.hausdorff n univ)⁻¹ • Riemann.hausdorff n := by
  rw [normalized,Riemann.normalized]

end FlagAreas.Unitary
