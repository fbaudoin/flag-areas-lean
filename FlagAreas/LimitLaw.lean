module

public import FlagAreas.Cauchy
public import FlagAreas.WeakLimit

/-! The independent Cauchy target for the area and winding theorems. -/

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

namespace FlagAreas

/-- Product of n independent centered Cauchy laws at scale n − 1,
transported from the function space to Euclidean space. -/
noncomputable def limitLaw (n : ℕ) : ProbabilityMeasure (State n) :=
  ⟨(Measure.pi (fun _ : Fin n => cauchyMeasure 0 ((n - 1 : ℕ) : ℝ≥0))).map (WithLp.toLp 2),
    (Measure.isProbabilityMeasure_map_iff
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.aemeasurable).mpr inferInstance⟩

theorem charFun_limitLaw {n : ℕ} (hn : 2 ≤ n) (u : State n) :
    charFun (limitLaw n) u = (limitValue u : ℂ) := by
  apply product_charFun (cauchyMeasure 0 ((n - 1 : ℕ) : ℝ≥0))
  intro s
  rw [charFun_cauchy_zero, NNReal.coe_natCast, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

/-- Section 4.4 reduced to a vanishing bound on the error between the
weighted right side and the characteristic function of the rescaled laws. -/
theorem tendsto_limitLaw_of_weighted {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ j, 0 < x j)
    (laws : ℝ → ProbabilityMeasure (State n))
    (approx : ∀ u : State n, ∃ err : ℝ → ℝ,
      (∀ᶠ t in atTop, dist (weightedRhs x u t : ℂ) (charFun (laws t) u) ≤ err t) ∧
        Tendsto err atTop (𝓝 0)) :
    Tendsto laws atTop (𝓝 (limitLaw n)) :=
  weakLimit_of_weighted hx laws (limitLaw n) (charFun_limitLaw hn) approx

end FlagAreas
