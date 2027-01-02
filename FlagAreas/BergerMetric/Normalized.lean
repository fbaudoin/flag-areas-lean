module

public import FlagAreas.BergerMetric.Volume
public import FlagAreas.BergerMetric.Projection

/-! All nondegenerate Berger metrics give the same normalized spherical volume. -/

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

open scoped FlagAreas.Normal
open FlagAreas.Normal (rightIso)
attribute [local instance] tanNormable

open MeasureTheory
open FlagAreas.Normal (haar)
open FlagAreas.Metric (action action_cont action_law column column_law)
open FlagAreas.Surface (row_meas)
open scoped ENNReal

def probability (n : ℕ) [NeZero n] (hb : b ≠ 0) : Measure (Sphere n) :=
  (hausdorff n hb univ)⁻¹ • hausdorff n hb

instance prob (n : ℕ) [NeZero n] (hb : b ≠ 0) : IsProbabilityMeasure (probability n hb) := by
  have := hausdorff_finite n hb
  have H := hausdorff_pos hb (project (0 : Fin n) 1)
  exact ⟨by rw [probability,smul_apply,smul_eq_mul,
    ENNReal.inv_mul_cancel H.ne' (measure_ne_top _ _)]⟩

theorem normalized (n : ℕ) [NeZero n] (hb : b ≠ 0) :
    (probability n hb).map (fun x => row x.val) = Surface.normalized n := by
  let r : Fin n := 0
  have hc := action_cont n
  ext A he
  have K := (Measure.prod_apply (μ := probability n hb) (ν := haar n) (hc.measurable he)).symm.trans
    (Measure.prod_apply_symm (hc.measurable he))
  have L (x : Sphere n) : haar n (action x ⁻¹' A) = Surface.normalized n A := by
    have H := hc.comp ((continuous_const (y := x)).prodMk continuous_id)
    rw [← Measure.map_apply (show Measurable (action x) from H.measurable) he,action_law x r,column_law]
  have R (V : Frame n) : probability n hb ((fun x => action x V) ⁻¹' A) =
      (probability n hb).map (fun x => row x.val) A := by
    let W := Berger.flipFrame V
    have H := (rotate_smooth W).continuous.measurable
    change probability n hb (((fun x : Sphere n => row x.val) ∘ rotate W) ⁻¹' A) = _
    rw [← Measure.map_apply (row_meas.comp H) he,← Measure.map_map row_meas H,
      probability,Measure.map_smul,hausdorff_rotate]
    exact H.aemeasurable
  change (∫⁻ x, haar n (action x ⁻¹' A) ∂probability n hb) =
    ∫⁻ V, probability n hb ((fun x => action x V) ⁻¹' A) ∂haar n at K
  simpa only [L,R,lintegral_const,measure_univ,mul_one] using K.symm


theorem probability_eq (n : ℕ) [NeZero n] (hb : b ≠ 0) :
    probability n hb = Surface.sigma n := by
  have H : MeasurableEmbedding (fun x : Sphere n => row x.val) :=
    (show Continuous (fun x : Sphere n => row x.val) from
      Surface.row_cont.comp continuous_subtypeVal).measurableEmbedding
        (fun _ _ h => Subtype.ext ((coords n).injective h))
  exact H.map_injective (normalized n hb)

end FlagAreas.BergerMetric
