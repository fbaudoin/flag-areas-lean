module

public import FlagAreas.MatrixProblem

/-! Lifted sum-of-squares tests with no prescribed polar drift or brackets. -/

open MeasureTheory Set Filter Topology
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Geometry

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {D : Directions n} {B : Cov n} {A : ℝ → Ω → State n} {a : State n}

theorem horizontal_squares (U : Frame n) (r : Fin n) (a : Coord n)
    (hu : InChart U r) (f : Test n)
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (weights U r, a)) :
    squares horizontalDir U r a f = jointGenerator f (weights U r) a := by
  rw [squares_eq _ U r a hu f hf, horizontal_data]
  have he := polar_apply 0 (U r) (weight_pos U r hu) f a
  simp [angularGenerator] at he
  exact he

theorem unitary_squares (U : Frame n) (r : Fin n) (a : Coord n)
    (hu : InChart U r) (f : Test n)
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (weights U r, a)) :
    squares direction U r a f = angularGenerator (berger (Real.sqrt 2)) f (weights U r) a := by
  have he : (berger (Real.sqrt 2) : Cov n) = delta := by
    funext j k
    simp [berger, delta, Real.sq_sqrt]
  rw [squares_eq _ U r a hu f hf, unitary_data, he]
  exact polar_apply delta (U r) (weight_pos U r hu) f a

/-- On the lifted coordinate space evaluate the generator by following
each matrix exponential curve and tracking the local change of argument. -/
def SquaresProblem (D : Directions n) (r : Fin n) (P : Measure Ω)
    (ℱ : Filtration ℝ≥0 m) (U : ℝ → Ω → Frame n) (A : ℝ → Ω → State n) : Prop :=
  ∀ f : Test n, (∀ p : Coord n × Coord n, (∀ j, 0 < p.1 j) →
    ContDiffAt ℝ 2 (Function.uncurry f) p) →
    LocalTest P ℱ (fun t ω => f (weights (U t ω) r) (A t ω))
      (fun t ω => squares D (U t ω) r (A t ω) f)

theorem SquaresProblem.nonexit [IsProbabilityMeasure P] (p : SquaresProblem D r P ℱ U A)
    (h : ∀ X : Frame n, matrixData D (X r) = rowModel B (X r))
    (hn : 2 ≤ n) (hv : InChart V r)
    (paths : ∀ᵐ ω ∂P, ContinuousOn (fun t => U t ω) (Ici 0))
    (init : ∀ᵐ ω ∂P, U 0 ω = V) : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → InChart (U t ω) r := by
  refine frame_nonexit (ℱ := ℱ) ?_ hn hv paths init
  intro j δ hδ
  apply LocalTest.of_complex
  apply (p (fun y _ => (barrier δ (y j) : ℂ)) (barrier_smooth j hδ)).congr
  exact ae_of_all _ fun ω t _ => ⟨rfl, matrixBarrier_op h (U t ω) j hδ⟩

theorem SquaresProblem.frame (p : SquaresProblem D r P ℱ U A)
    (h : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → InChart (U t ω) r) : FrameProblem D r P ℱ U A := by
  intro f hf
  apply (p f hf).congr
  filter_upwards [h] with ω hω
  intro t ht
  exact ⟨rfl, squares_eq D (U t ω) r _ (hω t ht) f (hf _ (weight_pos _ _ (hω t ht)))⟩

theorem squares_limit (hn : 2 ≤ n) (hv : InChart V r)
    (P : ProbabilityMeasure Ω) (p : FramePaths P U A)
    (init : ∀ᵐ ω ∂(P : Measure Ω), U 0 ω = V ∧ A 0 ω = a)
    (problem : SquaresProblem D r P ℱ U A)
    (h : ∀ X : Frame n, matrixData D (X r) = rowModel B (X r)) :
    Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) := by
  have hc := problem.nonexit h hn hv (p.paths.mono fun _ h => h.1) (init.mono fun _ h => h.1)
  exact frame_limit hn hv P p init (problem.frame hc) h

end FlagAreas.Geometry
