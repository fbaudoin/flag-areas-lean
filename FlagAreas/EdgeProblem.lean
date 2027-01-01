module

public import FlagAreas.NonExit
public import FlagAreas.Characteristics

/-! From the real and imaginary pair drivers to the area limit. -/

open MeasureTheory Set Filter Topology
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {n : ℕ} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}

def DataProblem (c : ℝ → Ω → Characteristics n) (P : Measure Ω)
    (ℱ : Filtration ℝ≥0 m) (Y : ℝ → Ω → Coord n) (A : ℝ → Ω → State n) : Prop :=
  ∀ f : Coord n → Coord n → ℂ,
    (∀ p : Coord n × Coord n, (∀ j, 0 < p.1 j) →
      ContDiffAt ℝ 2 (Function.uncurry f) p) →
    LocalTest P ℱ (fun t ω => f (Y t ω) (A t ω))
      (fun t ω => (c t ω).apply f (Y t ω) (A t ω))

theorem DataProblem.congr {c d : ℝ → Ω → Characteristics n} (p : DataProblem c P ℱ Y A)
    (h : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → c t ω = d t ω) : DataProblem d P ℱ Y A := by
  intro f hf
  apply (p f hf).congr
  filter_upwards [h] with ω hω
  exact fun t ht => ⟨rfl, by rw [hω t ht]⟩

abbrev EdgeProblem (P : Measure Ω) (ℱ : Filtration ℝ≥0 m)
    (Y : ℝ → Ω → Coord n) (A : ℝ → Ω → State n) :=
  DataProblem (fun t ω => edgeData (Y t ω)) P ℱ Y A

def UnitMass (P : Measure Ω) (Y : ℝ → Ω → Coord n) :=
  ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → ∑ i, Y t ω i = 1

/-- Only use radial tests up to this point. Their drift is well defined
even at the boundary, independently of any angular convention there. -/
theorem EdgeProblem.interior [IsProbabilityMeasure P] (problem : EdgeProblem P ℱ Y A)
    (hn : 2 ≤ n) {x : Coord n} (hx : ∀ j, 0 < x j)
    (init : ∀ᵐ ω ∂P, Y 0 ω = x) (p : ClosedPaths P Y A) (hs : UnitMass P Y) :
    InteriorPaths P Y A := by
  refine p.interior_of_barrier (ℱ := ℱ) hn hx init ?_
  intro j δ hδ
  apply LocalTest.of_complex
  apply (problem (fun y _ => (barrier δ (y j) : ℂ)) (barrier_smooth j hδ)).congr
  filter_upwards [p.paths, hs] with ω hω hm
  intro t ht
  refine ⟨rfl, ?_⟩
  rw [edgeData_radial (fun i => (hω.2.2 t ht i).1) (hm t ht), jointGenerator_radial]

theorem EdgeProblem.joint (problem : EdgeProblem P ℱ Y A)
    (p : InteriorPaths P Y A) (hs : UnitMass P Y) : JointProblem P ℱ Y A := by
  intro f hf
  apply (problem f hf).congr
  filter_upwards [p.paths, hs] with ω hω hm
  intro t ht
  exact ⟨rfl, by rw [edgeData_eq (fun i => (hω.2.2 t ht i).1) (hm t ht), jointData_apply]⟩

theorem area_limit_of_edges (hn : 2 ≤ n) {x : Coord n} (hx : ∀ j, 0 < x j)
    (P : ProbabilityMeasure Ω) (p : ClosedPaths P Y A) (hs : UnitMass P Y)
    (init : ∀ᵐ ω ∂(P : Measure Ω), Y 0 ω = x ∧ A 0 ω = 0)
    (problem : EdgeProblem P ℱ Y A) :
    Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) := by
  have hp := problem.interior hn hx (init.mono fun _ h => h.1) p hs
  exact area_limit_of_joint_problem hn hx P hp init (problem.joint hp hs)

end FlagAreas
