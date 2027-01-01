module

public import FlagAreas.PolarProblem

/-! Processes on unitary frames with polar martingale tests. -/

open MeasureTheory Set Filter Topology
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Geometry

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {A : ℝ → Ω → State n}
    {r : Fin n} {V : Frame n} {a : State n} {D : Directions n}

def rowPath (U : ℝ → Ω → Frame n) (r : Fin n) (t : ℝ) (ω : Ω) : Row n := U t ω r

structure FramePaths (P : Measure Ω) (U : ℝ → Ω → Frame n) (A : ℝ → Ω → State n) : Prop where
  entry : ∀ t i j, Measurable fun ω => U t ω i j
  angle : ∀ t, Measurable (A t)
  paths : ∀ᵐ ω ∂P, ContinuousOn (fun t => U t ω) (Ici 0) ∧ ContinuousOn (fun t => A t ω) (Ici 0)

theorem FramePaths.closed (p : FramePaths P U A) (r : Fin n) :
    ClosedPaths P (massPath (rowPath U r)) A := by
  refine ⟨fun t j => (p.entry t r j).norm.pow_const 2, p.angle, ?_⟩
  filter_upwards [p.paths] with ω h
  refine ⟨fun j => ?_, h.2, fun t _ j => weights_mem (U t ω) r j⟩
  have hc : Continuous (fun X : Frame n => (X : Mat n)) := continuous_subtypeVal
  exact (((hc.matrix_elem r j).comp_continuousOn h.1).norm).pow 2

/-- The polar tests take their coefficients directly from the matrices D.
The definition does not require the polar covariance identities as input. -/
abbrev FrameProblem (D : Directions n) (r : Fin n) (P : Measure Ω) (ℱ : Filtration ℝ≥0 m)
    (U : ℝ → Ω → Frame n) (A : ℝ → Ω → State n) :=
  DataProblem (fun t ω => (matrixData D (rowPath U r t ω)).polar (rowPath U r t ω))
    P ℱ (massPath (rowPath U r)) A

theorem FrameProblem.polar (problem : FrameProblem D r P ℱ U A) {B : Cov n}
    (h : ∀ X : Frame n, matrixData D (X r) = rowModel B (X r)) :
    PolarProblem B P ℱ (rowPath U r) A := by
  apply DataProblem.congr problem
  exact ae_of_all _ fun ω t _ => by simp only [rowPath, h]

theorem FrameProblem.nonexit [IsProbabilityMeasure P] (problem : FrameProblem D r P ℱ U A)
    {B : Cov n} (h : ∀ X : Frame n, matrixData D (X r) = rowModel B (X r))
    (hn : 2 ≤ n) (hv : InChart V r) (p : FramePaths P U A)
    (init : ∀ᵐ ω ∂P, U 0 ω = V) : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → InChart (U t ω) r := by
  have H := (problem.polar h).interior hn (weight_pos V r hv)
    (init.mono fun ω hω => by rw [massPath, rowPath, hω]; rfl) (p.closed r)
  filter_upwards [H.paths] with ω hω
  intro t ht j hj
  have hpos := (hω.2.2 t ht j).1
  simp [massPath, masses, rowPath, hj] at hpos

theorem frame_limit (hn : 2 ≤ n) (hv : InChart V r)
    (P : ProbabilityMeasure Ω) (p : FramePaths P U A)
    (init : ∀ᵐ ω ∂(P : Measure Ω), U 0 ω = V ∧ A 0 ω = a)
    (problem : FrameProblem D r P ℱ U A) {B : Cov n}
    (h : ∀ X : Frame n, matrixData D (X r) = rowModel B (X r)) :
    Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) := by
  refine polar_limit hn (weight_pos V r hv) P (p.closed r) (a := a) ?_ (problem.polar h)
  exact init.mono fun ω hω => ⟨by rw [massPath, rowPath, hω.1]; rfl, hω.2⟩

theorem horizontal_limit (hn : 2 ≤ n) (hv : InChart V r)
    (P : ProbabilityMeasure Ω) (p : FramePaths P U A)
    (init : ∀ᵐ ω ∂(P : Measure Ω), U 0 ω = V ∧ A 0 ω = 0)
    (problem : FrameProblem horizontalDir r P ℱ U A) :
    Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) :=
  frame_limit hn hv P p init problem (fun X => horizontal_data X r)

theorem unitary_winding_limit (hn : 2 ≤ n) (hv : InChart V r)
    (P : ProbabilityMeasure Ω) (p : FramePaths P U A)
    (init : ∀ᵐ ω ∂(P : Measure Ω), U 0 ω = V ∧ A 0 ω = a)
    (problem : FrameProblem direction r P ℱ U A) :
    Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) :=
  frame_limit hn hv P p init problem (fun X => unitary_data X r)

end FlagAreas.Geometry
