module

public import FlagAreas.BergerMetric.Problem
public import FlagAreas.Spherical.Start
public import FlagAreas.Hopf.Brownian

/-! Intrinsic sphere Brownian motion from any initial distribution. -/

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


open scoped FlagAreas.Normal FlagAreas.Unitary
open Berger Construction Mixture Spherical

theorem start (hb : b ≠ 0) (ν : Measure (Sphere n)) [IsProbabilityMeasure ν] :
    ∃ (R : ProbabilityMeasure (Spherical.Space n)) (ℱ : Filtration ℝ≥0
      (inferInstance : MeasurableSpace (Spherical.Space n))) (Z : ℝ → Spherical.Space n → Sphere n),
      Problem hb R ℱ Z ∧ (R : Measure _).map (Z 0) = ν := by
  let r : Fin n := 0
  let f := sectionFrame r ∘ position
  have hf : Measurable f := (section_meas r).comp (position_cont n).measurable
  let μ := ν.map f
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  obtain ⟨Q,U,q,hi,hq,hc⟩ := matrix_solution_continuous (1 : Frame n) (basis_skew b)
  let R := μ.prod (Q : Measure (Sample n))
  have C := motion_cont μ q
  have H : Berger.Model b R (enlarged n (history (Q : Measure (Sample n)))) (flipPath (motion U)) :=
    ⟨flip_cont C,motion_problem μ q hq hc⟩
  let Z := fun t y => project r (flipPath (motion U) t y)
  refine ⟨R.toProbabilityMeasure,_,Z,(iff hb).mpr (Metric.problem (NeZero.pos n) hb (H.diffusion r)),?_⟩
  have hm := Normal.observed C le_rfl
  have he : R.map (motion U 0) = μ := motion_initial hi
  apply (embedding n).map_injective
  have hZ : Measurable (Z 0) := (embedding n).measurable_comp_iff.mp
    ((Metric.column_cont r).measurable.comp hm)
  rw [Measure.map_map (embedding n).measurable hZ]
  change R.map (Metric.column r ∘ motion U 0) = _
  rw [← Measure.map_map (Metric.column_cont r).measurable hm,he,
    show μ = ν.map f from rfl,Measure.map_map (Metric.column_cont r).measurable hf]
  exact congrArg (fun g => ν.map g) (funext fun x => section_spec r (sphere x))

theorem row_brownian (r : Fin n) {Y : ℝ → Ω → Frame n}
    (p : ContinuousFrame P ℱ Y) (h : Unitary.Problem P ℱ Y) :
    Problem Hopf.speed_ne P ℱ (fun t y => project r (Y t y)) :=
  (iff _).mpr (Hopf.brownian r p h)

end FlagAreas.BergerMetric
