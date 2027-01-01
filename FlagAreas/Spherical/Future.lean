module

public import FlagAreas.Spherical.Restart

/-! A representation of the future by an independent frame motion. -/

open Filter Topology MeasureTheory Set Matrix Complex
open FlagAreas.Geometry hiding normalized
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Spherical

open Berger Construction
open scoped FlagAreas.Normal
variable {n : ℕ} {b : ℝ} {z : Row n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {Z : ℝ → Ω → Row n}

open ProbabilityTheory Mixture
open scoped ENNReal
variable [IsProbabilityMeasure P] {s t : ℝ} {A : Set Ω}

variable {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 k} {U : ℝ → Γ → Frame n} {r : Fin n}

structure Driver (b : ℝ) (Q : Measure Γ) (𝒢 : Filtration ℝ≥0 k)
    (U : ℝ → Γ → Frame n) : Prop where
  cont : ContinuousFrame Q 𝒢 U
  init : ∀ᵐ y ∂Q, U 0 y = 1
  problem : MatrixProblem (basis b) Q 𝒢 U
  paths : ∀ y, ContinuousOn (fun t => U t y) (Ici 0)

theorem driver (r : Fin n) (b : ℝ) :
    ∃ (Q : ProbabilityMeasure (Sample n)) (U : ℝ → Sample n → Frame n),
      Driver b (Q : Measure (Sample n)) (history (Q : Measure (Sample n))) U := by
  let : NeZero n := ⟨r.pos.ne'⟩
  obtain ⟨Q,U,q,hi,hq,hc⟩ := matrix_solution_continuous (1 : Frame n) (basis_skew b)
  exact ⟨Q,U,q,hi,hq,hc⟩

omit [IsProbabilityMeasure Q] in
theorem Driver.meas (q : Driver b Q 𝒢 U) (ht : 0 ≤ t) : Measurable (U t) :=
  Normal.observed q.cont ht

def run (r : Fin n) (U : ℝ → Γ → Frame n) (z : Row n) (y : Γ) (t : ℝ≥0) :=
  Metric.column r (sectionFrame r z * U t y)

omit [IsProbabilityMeasure Q] in
theorem Driver.run_meas (q : Driver b Q 𝒢 U) (r : Fin n) :
    Measurable (Function.uncurry (run r U)) := by
  refine Measurable.of_eval fun t => ?_
  exact (Metric.column_cont r).measurable.comp
    (((section_meas r).comp measurable_fst).mul ((q.meas t.val_nonneg).comp measurable_snd))

theorem Driver.mixed (q : Driver b Q 𝒢 U) (r : Fin n) (p : Diffusion b P ℱ Z) :
    P.map (tracePath Z) = ((P.map (Z 0)).prod Q).map (Function.uncurry (run r U)) := by
  let ν := P.map (Z 0)
  have hν : ∀ᵐ z ∂ν, OnSphere z :=
    (ae_map_iff (p.meas le_rfl).aemeasurable sphere_compact.isClosed.measurableSet).mpr
      (p.paths.mono fun _ hw => hw.2 0 le_rfl)
  let μ := ν.map (sectionFrame r)
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (p.meas le_rfl).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (section_meas r).aemeasurable).mpr inferInstance
  have C := motion_cont μ q.cont
  have H : Model b (μ.prod Q) (enlarged n 𝒢) (flipPath (motion U)) :=
    ⟨flip_cont C,motion_problem μ q.cont q.problem q.paths⟩
  have he : (μ.prod Q).map (Metric.column r ∘ motion U 0) = ν := by
    rw [← Measure.map_map (Metric.column_cont r).measurable (Normal.observed C le_rfl),
      motion_initial q.init,show μ = ν.map (sectionFrame r) from rfl,
      Measure.map_map (Metric.column_cont r).measurable (section_meas r),
      Measure.map_congr (show Metric.column r ∘ sectionFrame r =ᵐ[ν] id from
        hν.mono fun _ hz => section_spec r hz),Measure.map_id]
  have h := H.diffusion r
  refine (p.law h he.symm).trans ?_
  have em : μ.prod Q = (ν.prod Q).map (Prod.map (sectionFrame r) id) := by
    rw [← Measure.map_prod_map ν Q (section_meas r) measurable_id,Measure.map_id]
  rw [em,Measure.map_map h.toMoments.trace_meas ((section_meas r).prodMap measurable_id)]
  rfl


theorem Driver.future (q : Driver b Q 𝒢 U) (r : Fin n) (p : Diffusion b P ℱ Z)
    (a : ℝ≥0) (ha : MeasurableSet[ℱ a] A) :
    (P.restrict A).map (tracePath (shift a Z)) =
      (((P.restrict A).map (Z a)).prod Q).map (Function.uncurry (run r U)) := by
  by_cases hA : P A = 0
  · rw [Measure.restrict_eq_zero.mpr hA]
    simp
  have := cond_isProbabilityMeasure hA
  have H := q.mixed r (on_event p a ha hA)
  have he : P.restrict A = P A • cond P A := by
    rw [ProbabilityTheory.cond,smul_smul,ENNReal.mul_inv_cancel hA (measure_ne_top _ _),one_smul]
  rw [he,Measure.map_smul,Measure.map_smul,Measure.prod_smul_left,Measure.map_smul,H]
  simp only [shift,add_zero]
  · exact (q.run_meas r).aemeasurable
  · exact (p.meas a.val_nonneg).aemeasurable
  · exact (restart p a).toMoments.trace_meas.aemeasurable


theorem Driver.at_time (q : Driver b Q 𝒢 U) (r : Fin n) (p : Diffusion b P ℱ Z)
    (a t : ℝ≥0) (ha : MeasurableSet[ℱ a] A) :
    (P.restrict A).map (Z (a+t : ℝ≥0)) =
      (((P.restrict A).map (Z a)).prod Q).map (fun w => run r U w.1 w.2 t) := by
  have H := congrArg (Measure.map (fun x : ℝ≥0 → Row n => x t)) (q.future r p a ha)
  rw [Measure.map_map (measurable_pi_apply _) (restart p a).toMoments.trace_meas,
    Measure.map_map (measurable_pi_apply _) (q.run_meas r)] at H
  exact H

end FlagAreas.Spherical
