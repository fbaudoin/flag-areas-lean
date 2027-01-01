module

public import FlagAreas.PathArea.Continuous
public import FlagAreas.Existence

/-! The area limit from a deterministic flag, with no supplied stochastic process. -/

open Filter Topology MeasureTheory
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas

open Geometry Area Construction PathArea

variable {n : ℕ} {r : Fin n}

/-- From an interior nested flag, construct a flag diffusion and a continuous
adapted area whose rescaled law tends to the independent Cauchy product. -/
theorem continuous_flag_area (hn : 2 ≤ n) (W : FullFlag n)
    (hw : ∀ j, 0 < W.weights r j) :
    ∃ (P : ProbabilityMeasure (Sample n))
      (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Sample n)))
      (X : ℝ → Sample n → FullFlag n) (A : ℝ → Sample n → State n),
      (∀ᵐ ω ∂(P : Measure _), X 0 ω = W) ∧ FlagDiffusion P ℱ r X ∧
      (∀ t, Measurable (A t)) ∧ (∀ t : ℝ≥0, Measurable[ℱ t] (A t)) ∧
      (∀ᵐ ω ∂(P : Measure _), Continuous (fun t => A t ω)) ∧
      AllSums P r (flagCoordinates X r) A ∧
      Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) := by
  obtain ⟨V,rfl⟩ := flag_surjective W
  have hv : InChart V r := by
    intro j h
    have H := hw j
    simp [flag_weights,weights,h] at H
  have : NeZero n := ⟨by omega⟩
  obtain ⟨P,U,p,i,hp⟩ := matrix_solution V direction_skew
  have hi : ∀ᵐ ω ∂(P : Measure (Sample n)), projection U 0 ω = flag V :=
    i.mono fun _ hx => congrArg flag hx
  obtain ⟨A,ha⟩ := continuous_area_limit hn hv P (Or.inl rfl) p hp hi
  exact ⟨P,_,projection U,A,hi,unitary_projection hn hv p i hp,ha⟩

end FlagAreas
