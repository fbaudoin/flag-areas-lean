module

public import FlagAreas.Transport.Initial

/-! Independent horizontal and vertical components of unitary Brownian motion. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Transport

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t T : ℝ} {M : Mesh T} [IsProbabilityMeasure P]

open FlagAreas.Normal
variable {B : Driver.Noise n Ω}

open ProbabilityTheory
open Strong (relative future)
open Symmetry (flagPath flagPath_meas)
open FlagAreas.Bundle (signal signal_meas Signals)

open scoped FlagAreas.Symmetry

def framePath (U : ℝ → Ω → Frame n) (x : Ω) (t : ℝ≥0) := U t x

variable {V : ℝ → Ω → Frame n}

theorem independent (hn : 2 ≤ n) (h : MatrixProblem direction P ℱ U)
    (b : Driver.Solution P ℱ U B 1 n) (p : Lift P ℱ (projection U) (U 0) V) :
    IndepFun (framePath V) (signal B) P := by
  have : NeZero n := ⟨by omega⟩
  have d := Normal.project b.continuous h (.inl rfl)
  obtain ⟨a,q⟩ := select_lift d (Strong.start_meas b.continuous) (.of_forall fun _ => rfl)
  let f (z : Frame n × PathArea.Paths n) (t : ℝ≥0) :=
    lift a t z.2 * phaseMatrix (gauge z.1)
  have hf : Measurable f := Measurable.of_eval fun t =>
    ((lift_meas a t).comp measurable_snd).mul
      (Symmetry.phase_continuous.measurable.comp (gauge_borel.comp measurable_fst))
  refine ((projected_independent hn b).comp hf measurable_id).congr ?_ .rfl
  filter_upwards [q.unique p] with x hx
  exact funext fun t => hx t t.val_nonneg

theorem split (hn : 2 ≤ n) (p : ContinuousFrame P ℱ U) (h : Unitary.Problem P ℱ U) :
    ∃ V B, Lift P ℱ (projection U) (U 0) V ∧ Driver.Solution P ℱ U B 1 n ∧
      IndepFun (framePath V) (signal B) P ∧
      ∀ᵐ x ∂P, ∀ t, 0 ≤ t → U t x = V t x * phaseMatrix (spin B t x) := by
  have : NeZero n := ⟨by omega⟩
  have g := Unitary.problem_iff.mp h
  obtain ⟨B,hb⟩ := Driver.full p g
  obtain ⟨V,hv⟩ := exists_lift (Normal.project p g (.inl rfl)) (Strong.start_meas p)
    (.of_forall fun _ => rfl)
  exact ⟨V,B,hv,hb,independent hn g hb hv,factor g hb hv⟩

end FlagAreas.Transport
