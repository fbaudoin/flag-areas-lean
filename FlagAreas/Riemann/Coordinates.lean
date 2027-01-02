module

public import FlagAreas.Riemann.Pair

/-! Local expressions for the derivatives and the bilinear field. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal FlagAreas.Atlas Manifold

@[expose] public noncomputable section

namespace FlagAreas.Riemann

open FlagAreas.Normal FlagAreas.Atlas
variable {n : ℕ} {A B : Mat n} {U V : Frame n} {W : FullFlag n} {x : Space n}

attribute [local instance high] matrixTopology

open Bundle ContinuousLinearMap
attribute [local instance] tanNormable
local notation "I" => 𝓘(ℝ, Space n)
local notation "J" => 𝓘(ℝ, Mat n)


def matrixField (j : Fin n) (W : FullFlag n) :=
  inTangentCoordinates I J id (line j) (dLine j) W

theorem matrixField_smooth (j : Fin n) (W : FullFlag n) :
    ContMDiffAt I 𝓘(ℝ, Space n →L[ℝ] Mat n) ∞ (matrixField j W) W :=
  (line_smooth j W).mfderiv_const (by simp)


def coordinates (W V : FullFlag n) :=
  inCoordinates (Space n) (TangentSpace I) (Space n →L[ℝ] ℝ)
    (fun Y : FullFlag n => Tangent Y →L[ℝ] ℝ) W V W V (form V)



theorem coordinates_apply (W Y : FullFlag n)
    (hy : Y ∈ (trivializationAt (Space n) (TangentSpace I) W).baseSet)
    (v w : Space n) :
    coordinates W Y v w =
      form Y ((trivializationAt (Space n) (TangentSpace I) W).symm Y v)
        ((trivializationAt (Space n) (TangentSpace I) W).symm Y w) := by
  have ht : Y ∈ (trivializationAt ℝ (Bundle.Trivial (FullFlag n) ℝ) W).baseSet := by simp
  unfold coordinates
  erw [inCoordinates_apply_eq₂ (𝕜 := ℝ) hy hy ht,Trivialization.coe_linearMapAt]
  simp only [ite_eq_left ht]
  rfl

theorem coordinates_eq (W Y : FullFlag n)
    (hy : Y ∈ (trivializationAt (Space n) (TangentSpace I) W).baseSet) :
    coordinates W Y = (1/4:ℝ) • ∑ j : Fin n, pull (matrixField j W Y) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [coordinates_apply W Y hy]
  simp [form,pull_apply,push,matrixField,inTangentCoordinates,inCoordinates]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he (z : Space n) : (trivializationAt (Space n) (TangentSpace I) W).symm Y z =
      (trivializationAt (Space n) (TangentSpace I) W).symmL ℝ Y z :=
    (Trivialization.symmL_apply _ hy z).symm
  rw [he v,he w]
  rfl


abbrev Bil (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

theorem coordinates_smooth (W : FullFlag n) :
    ContMDiffAt I 𝓘(ℝ, Bil (Space n)) ∞ (coordinates W) W := by
  have H (j : Fin n) : ContMDiffAt I 𝓘(ℝ, Bil (Space n)) ∞
      (fun Y => pull (matrixField j W Y)) W :=
    (contMDiff_iff_contDiff.mpr (pull_smooth.of_le (by simp))).contMDiffAt.comp W
      (matrixField_smooth j W)
  have G := contMDiffAt_finsetSum (t := Finset.univ)
    (f := fun j Y => pull (matrixField j W Y)) (fun j _ => H j)
  have hs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun _ => (1/4:ℝ)) W := contMDiffAt_const
  refine (hs.smul G).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt (Space n) (TangentSpace I) W).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt _ _ _)] with Y hY using coordinates_eq W Y hY

end FlagAreas.Riemann
