module

public import FlagAreas.BergerMetric.Kernel
public import FlagAreas.BergerMetric.Problem

/-! The heat kernel after finite stopping times on the intrinsic sphere. -/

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

variable {f : Sphere n → ℝ} {F : Row n → ℝ}

attribute [local instance] tanNormable
open MeasureTheory
variable {g : Sphere n → ℝ} {G L : Row n → ℝ}

open scoped NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Sphere n}

open scoped ENNReal
variable {s t : ℝ}


open FlagAreas.Normal (Known)
variable [IsProbabilityMeasure P] {τ : Ω → ℝ≥0} {A : Set Ω} {hb : b ≠ 0}

theorem Problem.ambient (p : Problem hb P ℱ X) :
    Berger.Diffusion b P ℱ (ambientPath X) :=
  (Metric.iff (NeZero.pos n) hb).mp ((iff hb).mp p)

theorem stopped (p : Problem hb P ℱ X) (hτ : Known ℱ τ univ) (a : ℝ≥0) :
    AEMeasurable (fun x => X (τ x+a : ℝ≥0) x) P := by
  apply (embedding n).aemeasurable_comp_iff.mp
  exact Spherical.stopped_meas p.ambient hτ a.val_nonneg

theorem transition (hn : 2 ≤ n) (p : Problem hb P ℱ X) {a : ℝ≥0} (ha : 0 < a)
    (hτ : Known ℱ τ univ) (hA : Known ℱ τ A)
    {B : Set (Sphere n)} (hB : MeasurableSet B) :
    (P.restrict A).map (fun x => X (τ x+a : ℝ≥0) x) B =
      ∫⁻ z, ∫⁻ w in B, density b a z w ∂probability n hb
        ∂(P.restrict A).map (fun x => X (τ x) x) := by
  have he := (embedding n).measurableSet_image' hB
  have H := GlobalHeat.strong hn hb ha p.ambient hτ hA he
  let Z (c : ℝ≥0) (x : Ω) := X (τ x+c : ℝ≥0) x
  have e (c : ℝ≥0) :
      (P.restrict A).map (fun x => ambientPath X (τ x+c : ℝ≥0) x) =
        ((P.restrict A).map (Z c)).map position :=
    (AEMeasurable.map_map_of_aemeasurable (embedding n).measurable.aemeasurable
      (stopped p hτ c).restrict).symm
  have e0 := e 0
  simp only [Z,add_zero] at e0
  have hm := GlobalHeat.density_meas hn hb (show 0 < (a : ℝ) from ha)
  have : IsProbabilityMeasure (Surface.normalized n) := by
    rw [← normalized n hb]
    exact (Measure.isProbabilityMeasure_map_iff Surface.row_meas.aemeasurable).mpr inferInstance
  rw [e a,e0,Measure.map_apply (embedding n).measurable he,
    Set.preimage_image_eq _ (position_injective n),lintegral_map
      (hm.lintegral_prod_right (ν := (Surface.normalized n).restrict (position '' B)))
      (embedding n).measurable] at H
  refine H.trans ?_
  apply lintegral_congr
  intro z
  rw [← normalized n hb,setLIntegral_map he hm.of_uncurry_left Surface.row_meas]
  change (∫⁻ w in position ⁻¹' (position '' B), density b a z w ∂probability n hb) = _
  rw [Set.preimage_image_eq _ (position_injective n)]

end FlagAreas.BergerMetric
