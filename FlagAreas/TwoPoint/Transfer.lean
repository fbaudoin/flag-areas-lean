module

public import FlagAreas.TwoPoint.Mixture
public import FlagAreas.Berger.LiftLaw
public import FlagAreas.Mixture.Area

/-! Transfer from the independent mixture by uniqueness of the matrix path law. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Endpoint FlagAreas.Dirichlet
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.TwoPoint

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}
    {u x y : Coord n} {t : ℝ}
open scoped FlagAreas.Normal
open Mixture Area Construction

variable {μ : Measure (Frame n)} {E : Set (Pair n)} [IsProbabilityMeasure P]

open Uniqueness

def observe (r : Fin n) (s : ℝ≥0) (z : Trace n) : Data n :=
  ((masses (z 0 r),masses (z s r)),Berger.liftTrace (fun t => z t r) s)

theorem observe_meas (r : Fin n) (s : ℝ≥0) : Measurable (observe r s) := by
  have H (s : ℝ≥0) : Measurable (fun z : Trace n => z s r) :=
    (measurable_pi_apply r).comp (measurable_pi_apply s)
  have G : Measurable (masses (n := n)) := by unfold masses; fun_prop
  exact ((G.comp (H 0)).prodMk (G.comp (H s))).prodMk
    ((measurable_pi_apply s).comp (Berger.lift_meas.comp (Measurable.of_eval H)))

omit m in
theorem observe_eq (r : Fin n) (U : ℝ → Ω → Frame n) (s : ℝ≥0) :
    observe r s ∘ tracePath U = data r U s := by
  funext ω
  exact Prod.ext rfl (Berger.lift_trace (rowPath U r) ω s)

variable {Γ : Type*} [b : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 b} {W : ℝ → Γ → Frame n}

theorem data_law [NeZero n] (p : ContinuousFrame P ℱ U) (hp : MatrixProblem horizontalDir P ℱ U)
    (q : ContinuousFrame Q 𝒢 W) (hq : MatrixProblem horizontalDir Q 𝒢 W)
    (hi : P.map (U 0) = Q.map (W 0)) (r : Fin n) (ht : 0 ≤ t) :
    P.map (data r U t) = Q.map (data r W t) := by
  have e := (Normal.entry_embedding n).measurable
  have h : P.map (readFrame U 0) = Q.map (readFrame W 0) := by
    have H := congrArg (Measure.map Symmetry.entries) hi
    rw [Measure.map_map e (Normal.observed p le_rfl),
      Measure.map_map e (Normal.observed q le_rfl)] at H
    exact H
  have H := congrArg (Measure.map (observe r ⟨t,ht⟩))
    (Uniqueness.law horizontalDir_skew p hp q hq h)
  rw [Measure.map_map (observe_meas r ⟨t,ht⟩) (trace_meas p),
    Measure.map_map (observe_meas r ⟨t,ht⟩) (trace_meas q),observe_eq r U ⟨t,ht⟩,observe_eq r W ⟨t,ht⟩] at H
  exact H

theorem matrix_test (hn : 2 ≤ n) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem horizontalDir P ℱ U) (hi : ∀ᵐ ω ∂P, InChart (U 0 ω) r)
    (ht : 0 < t) (u : Coord n) (he : MeasurableSet E) :
    ∫ ω, test u t E (data r U t ω) ∂P = 0 := by
  have : NeZero n := ⟨by omega⟩
  let μ := P.map (U 0)
  have hm := Normal.observed p le_rfl
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hv : ∀ᵐ V ∂μ, InChart V r :=
    (ae_map_iff hm.aemeasurable (Mixture.chart_event r)).mpr hi
  obtain ⟨Q,W,q,i,hq,hc⟩ := matrix_solution_continuous (1 : Frame n) horizontalDir_skew
  have g := motion_cont μ q
  have H := data_law p hp g (motion_problem μ q hq hc) (motion_initial i).symm r ht.le
  rw [← integral_map (data_meas p r ht.le).aemeasurable
    (test_meas hn u ht he).aestronglyMeasurable,H,
    integral_map (data_meas g r ht.le).aemeasurable (test_meas hn u ht he).aestronglyMeasurable]
  exact mixture hn hv q hq i ht u he

end FlagAreas.TwoPoint
