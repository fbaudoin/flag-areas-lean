module

public import FlagAreas.BergerMetric.Distance
public import FlagAreas.Riemann.Hausdorff

/-! The Berger length metric gives finite, positive, rotation-invariant volume. -/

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

open MeasureTheory Manifold
open scoped ENNReal

def hausdorff (n : ℕ) [NeZero n] (hb : b ≠ 0) : Measure (Sphere n) :=
    letI := lengthMetric n hb
    letI := (lengthMetric n hb).toPseudoEMetricSpace
    letI := (lengthMetric n hb).toPseudoEMetricSpace.toEDist
    μH[((2*n-1 : ℕ) : ℝ)]

theorem hausdorff_finite (n : ℕ) [NeZero n] (hb : b ≠ 0) :
    IsFiniteMeasure (hausdorff n hb) := by
  let := bundle n hb
  let := continuousBundle n hb
  let := lengthMetric n hb
  let := (lengthMetric n hb).toPseudoEMetricSpace
  let := (lengthMetric n hb).toPseudoEMetricSpace.toEDist
  let : IsRiemannianManifold 𝓘(ℝ, Model n) (Sphere n) := ⟨fun _ _ => rfl⟩
  have : IsLocallyFiniteMeasure (hausdorff n hb) := by
    constructor
    intro x
    have H := Riemann.finite_near (E := Model n) x
    rw [show Module.finrank ℝ (Model n) = 2*n-1 by simp [Model]] at H
    exact H
  exact ⟨isCompact_univ.measure_lt_top⟩

theorem hausdorff_pos (hb : b ≠ 0) (x : Sphere n) : 0 < hausdorff n hb univ := by
  let := bundle n hb
  let := continuousBundle n hb
  let := lengthMetric n hb
  let := (lengthMetric n hb).toPseudoEMetricSpace
  let := (lengthMetric n hb).toPseudoEMetricSpace.toEDist
  let : IsRiemannianManifold 𝓘(ℝ, Model n) (Sphere n) := ⟨fun _ _ => rfl⟩
  have H := Riemann.positive_near (E := Model n) x univ_mem
  rw [show Module.finrank ℝ (Model n) = 2*n-1 by simp [Model]] at H
  exact H

theorem hausdorff_rotate (hb : b ≠ 0) (V : Frame n) :
    (hausdorff n hb).map (rotate V) = hausdorff n hb := by
  let := bundle n hb
  let := continuousBundle n hb
  let := lengthMetric n hb
  let := (lengthMetric n hb).toPseudoEMetricSpace
  let := (lengthMetric n hb).toPseudoEMetricSpace.toEDist

  let e : Sphere n ≃ᵢ Sphere n :=
    ⟨⟨rotate V,rotate V⁻¹,inverse V,fun x => by simpa using inverse V⁻¹ x⟩,isometry hb V⟩
  exact e.map_hausdorffMeasure _

end FlagAreas.BergerMetric
