module

public import FlagAreas.Transform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.LevyConvergence

open Filter Topology MeasureTheory

public section

namespace FlagAreas

abbrev State (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Continuous-time reduction to the weighted formula. The candidate law
still needs to be identified using its Fourier transform. -/
theorem weakLimit_of_weighted {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, 0 < x j)
    (laws : ℝ → ProbabilityMeasure (State n)) (target : ProbabilityMeasure (State n))
    (identify : ∀ u : State n, charFun target u = (limitValue u : ℂ))
    (approx : ∀ u : State n, ∃ err : ℝ → ℝ,
      (∀ᶠ t in atTop, dist (weightedRhs x u t : ℂ) (charFun (laws t) u) ≤ err t) ∧
        Tendsto err atTop (𝓝 0)) :
    Tendsto laws atTop (𝓝 target) := by
  refine tendsto_iff_seq_tendsto.mpr fun times ht => ?_
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun u => ?_
  rw [identify u]
  obtain ⟨err, bound, small⟩ := approx u
  exact (transform_tendsto hx u (φ := fun t => charFun (laws t) u) bound small).comp ht

/-- For an independent product, identifying the target reduces to the
one-dimensional transform at scale n − 1. -/
theorem product_charFun {n : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ s : ℝ, charFun ν s = (Real.exp (-((n : ℝ) - 1) * |s|) : ℂ))
    (u : State n) :
    charFun ((Measure.pi (fun _ : Fin n => ν)).map (WithLp.toLp 2)) u =
      (limitValue u : ℂ) := by
  rw [charFun_pi]
  simp_rw [hν, limitValue, Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod]

end FlagAreas
