module

public import FlagAreas.TwoPoint.Ratio

/-! Section 4.3. Uniqueness of the continuous conditional transform on the
relative interior. No pointwise meaning is assigned to an arbitrary version. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Endpoint FlagAreas.Dirichlet
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.TwoPoint

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}
    {u x y : Coord n} {t : ℝ}

/-- The explicit ratio, extended by zero off the interior, is continuous
relative to the interior in the endpoint variable. -/
theorem value_continuous (hn : 2 ≤ n) (hx : inside x) (ht : 0 < t) (u : Coord n) :
    ContinuousOn (fun y => value u t (x,y)) {y | inside y} := by
  obtain ⟨Q,Z,B,h,_,_⟩ := realization hn hx ht
  obtain ⟨R,hR,H⟩ := h.2 u
  apply (Complex.continuous_ofReal.comp_continuousOn (H t ht).1).congr
  intro y hy
  exact (value_eq u t hx hy).trans (congrArg Complex.ofReal
    (Bridge.formula_eq hR h.1 (by omega) hx hy ht (rate u)).symm)

/-- Two continuous versions coincide everywhere on the relative interior.
The strictly positive Jacobi transition density supplies the full support
needed to pass from almost-everywhere equality to pointwise equality. -/
theorem unique_version (hn : 2 ≤ n) (hx : inside x) (ht : 0 < t)
    (h : ConditionalArea P x Y A) (hm : Measurable (Y t))
    {f : Coord n → ℂ} (hf : Measurable f) (hc : ContinuousOn f {y | inside y})
    (he : P[fun ω => phase u (A t ω) | given (Y t)] =ᵐ[P] fun ω => f (Y t ω))
    (hy : inside y) : f y = ↑(Bridge.ratio u x y (rate u) t) := by
  have hi : ∀ᵐ ω ∂P, inside (Y t ω) :=
    (ae_map_iff hm.aemeasurable inside_meas).mp (law_inside h.1 (by omega) hx.simplex ht)
  rw [← value_eq u t hx hy]
  refine extend_eq h.1 (by omega) hx.simplex ht hc (value_continuous hn hx ht u) ?_ hy
  have hv : Measurable (fun z => value u t (x,z)) :=
    (value_meas hn u ht).comp (measurable_const.prodMk measurable_id)
  exact (ae_map_iff hm.aemeasurable (measurableSet_eq_fun hf hv)).mpr
    (he.symm.trans (fixed hn hx h ht hi u))

end FlagAreas.TwoPoint
