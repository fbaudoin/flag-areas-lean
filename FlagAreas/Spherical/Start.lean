module

public import FlagAreas.Spherical.Section

/-! Any initial probability on the sphere, including points on a coordinate hyperplane. -/

open Filter Topology MeasureTheory Set Matrix Complex
open FlagAreas.Geometry hiding normalized
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Spherical

open Berger Construction
open scoped FlagAreas.Normal
variable {n : ℕ} {b : ℝ} {z : Row n}

open Mixture
abbrev Space (n : ℕ) := Frame n × Sample n

theorem start (hn : 0 < n) (b : ℝ) (ν : Measure (Row n)) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ z ∂ν, OnSphere z) :
    ∃ (R : ProbabilityMeasure (Space n)) (ℱ : Filtration ℝ≥0
      (inferInstance : MeasurableSpace (Space n))) (Z : ℝ → Space n → Row n),
      Diffusion b R ℱ Z ∧ (R : Measure _).map (Z 0) = ν := by
  let : NeZero n := ⟨hn.ne'⟩
  let r : Fin n := ⟨0,hn⟩
  let μ := ν.map (sectionFrame r)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (section_meas r).aemeasurable).mpr inferInstance
  obtain ⟨Q,U,q,hi,hq,hc⟩ := matrix_solution_continuous (1 : Frame n) (basis_skew b)
  let R := μ.prod (Q : Measure (Sample n))
  have C := motion_cont μ q
  have H : Model b R (enlarged n (history (Q : Measure (Sample n)))) (flipPath (motion U)) :=
    ⟨flip_cont C,motion_problem μ q hq hc⟩
  refine ⟨R.toProbabilityMeasure,_,_,H.diffusion r,?_⟩
  change R.map (Metric.column r ∘ motion U 0) = ν
  have hm := Normal.observed C le_rfl
  have he : R.map (motion U 0) = μ := motion_initial hi
  rw [← Measure.map_map (Metric.column_cont r).measurable hm,he,
    show μ = ν.map (sectionFrame r) from rfl,Measure.map_map (Metric.column_cont r).measurable
      (section_meas r),Measure.map_congr (show Metric.column r ∘ sectionFrame r =ᵐ[ν] id from
        hν.mono fun _ hz => section_spec r hz),Measure.map_id]

theorem metric_start (hn : 0 < n) (hb : b ≠ 0) (ν : Measure (Row n)) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ z ∂ν, OnSphere z) :
    ∃ (R : ProbabilityMeasure (Space n)) (ℱ : Filtration ℝ≥0
      (inferInstance : MeasurableSpace (Space n))) (Z : ℝ → Space n → Row n),
      Metric.Problem b R ℱ Z ∧ (R : Measure _).map (Z 0) = ν := by
  obtain ⟨R,ℱ,Z,p,h⟩ := start hn b ν hν
  exact ⟨R,ℱ,Z,Metric.problem hn hb p,h⟩

end FlagAreas.Spherical
