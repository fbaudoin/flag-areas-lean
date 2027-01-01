module

public import FlagAreas.Construction.Solution
public import FlagAreas.Projection

/-! Existence of the projected flag diffusion and its joint area limit. -/

open Filter Topology MeasureTheory
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas

open Geometry Area Construction

variable {n : ℕ} {V : Frame n} {r : Fin n}

/-- For either choice of directions, construct the probability law, frame,
projected diffusion and stochastic areas, starting from a frame in the chart. -/
theorem flag_area_existence (hn : 2 ≤ n) (hv : InChart V r)
    (D : Directions n) (hd : D = direction ∨ D = horizontalDir) :
    ∃ (P : ProbabilityMeasure (Sample n))
      (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Sample n)))
      (U : ℝ → Sample n → Frame n) (A : ℝ → Sample n → State n),
      ContinuousFrame P ℱ U ∧ (∀ᵐ ω ∂(P : Measure _), U 0 ω = V) ∧
      MatrixProblem D P ℱ U ∧ FlagDiffusion P ℱ r (projection U) ∧
      (∀ t, Measurable (A t)) ∧ AllSums P r (flagCoordinates (projection U) r) A ∧
      Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) := by
  have : NeZero n := ⟨by omega⟩
  have hD : ∀ i j, Skew (D i j) := by
    rcases hd with rfl | rfl
    · exact direction_skew
    · exact horizontalDir_skew
  obtain ⟨P,U,p,init,problem⟩ := matrix_solution V hD
  obtain ⟨diff,A,hm,hs,hl⟩ := projected_flag_theorem hn hv P p init
    (by rcases hd with rfl | rfl; exact Or.inl problem; exact Or.inr problem)
  exact ⟨P,_,U,A,p,init,problem,diff,hm,hs,hl⟩

end FlagAreas
