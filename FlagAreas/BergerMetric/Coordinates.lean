module

public import FlagAreas.BergerMetric.Pair

/-! Local coefficients of the smooth Berger metric. -/

open Filter Topology Set FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff Manifold RealInnerProductSpace

@[expose] public noncomputable section

namespace FlagAreas.BergerMetric

open Surface (E Sphere row)
open FlagAreas.Metric (dot)
variable {n : ℕ} [NeZero n] {b : ℝ}


local notation "I" => 𝓘(ℝ, Model n)
local notation "J" => 𝓘(ℝ, E n)

open Bundle ContinuousLinearMap


attribute [local instance] tanNormable

def inclusion (z : Sphere n) := (z : E n)

theorem analytic (n : ℕ) [NeZero n] :
    ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, E n) ω (inclusion (n := n)) :=
  contMDiff_coe_sphere

def field (b : ℝ) (W Y : Sphere n) :=
  (scale b Y.val).comp (inTangentCoordinates I J id inclusion (mfderiv I J inclusion) W Y)

theorem field_smooth (b : ℝ) (W : Sphere n) :
    ContMDiffAt I 𝓘(ℝ, Model n →L[ℝ] E n) ∞ (field b W) W := by
  have H : ContMDiff J 𝓘(ℝ, E n →L[ℝ] E n) ∞ (scale b) :=
    contMDiff_iff_contDiff.mpr ((scale_smooth b n).of_le (by simp))
  exact ((H.comp ((analytic n).of_le (by simp))) W).clm_comp
    ((analytic n W).mfderiv_const (by simp))

def coordinates (b : ℝ) (W V : Sphere n) :=
  inCoordinates (Model n) (TangentSpace I) (Model n →L[ℝ] ℝ)
    (fun Y : Sphere n => Tangent Y →L[ℝ] ℝ) W V W V (form b V)

theorem coordinates_apply (b : ℝ) (W Y : Sphere n)
    (hy : Y ∈ (trivializationAt (Model n) (TangentSpace I) W).baseSet)
    (v w : Model n) :
    coordinates b W Y v w =
      form b Y ((trivializationAt (Model n) (TangentSpace I) W).symm Y v)
        ((trivializationAt (Model n) (TangentSpace I) W).symm Y w) := by
  have ht : Y ∈ (trivializationAt ℝ (Bundle.Trivial (Sphere n) ℝ) W).baseSet := by simp
  unfold coordinates
  erw [inCoordinates_apply_eq₂ (𝕜 := ℝ) hy hy ht,Trivialization.coe_linearMapAt]
  simp only [ite_eq_left ht]
  rfl

theorem coordinates_eq (b : ℝ) (W Y : Sphere n)
    (hy : Y ∈ (trivializationAt (Model n) (TangentSpace I) W).baseSet) :
    coordinates b W Y = pull (field b W Y) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [coordinates_apply b W Y hy]
  simp [form,pull_apply,scaled,field,inTangentCoordinates,inCoordinates]
  have he (z : Model n) : (trivializationAt (Model n) (TangentSpace I) W).symm Y z =
      (trivializationAt (Model n) (TangentSpace I) W).symmL ℝ Y z :=
    (Trivialization.symmL_apply _ hy z).symm
  rw [he v,he w]
  rfl

abbrev Bil (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

theorem coordinates_smooth (b : ℝ) (W : Sphere n) :
    ContMDiffAt I 𝓘(ℝ, Bil (Model n)) ∞ (coordinates b W) W := by
  have H : ContMDiffAt I 𝓘(ℝ, Bil (Model n)) ∞
      (fun Y => pull (field b W Y)) W :=
    (contMDiff_iff_contDiff.mpr (pull_smooth.of_le (by simp))).contMDiffAt.comp W
      (field_smooth b W)
  refine H.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt (Model n) (TangentSpace I) W).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt _ _ _)] with Y hY using coordinates_eq b W Y hY

end FlagAreas.BergerMetric
