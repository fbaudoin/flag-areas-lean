module

public import FlagAreas.TwoPoint.Append
public import FlagAreas.TwoPoint.Restart

/-! Conditional area increments given the two weights or the intervening weight path. -/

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

def change (s : ℝ≥0) (A : ℝ → Ω → State n) (v : ℝ) (x : Ω) := A (s+v) x - A s x

omit m in
theorem wind_tail (r : Fin n) (U : ℝ → Ω → Frame n) (x : Ω)
    (hc : ContinuousOn (fun t => U t x) (Ici 0)) (hi : ∀ t, 0 ≤ t → InChart (U t x) r)
    (s : ℝ≥0) (ht : 0 ≤ t) :
    wind (rowPath (tailPath s U) r) t x = change s (wind (rowPath U r)) t x := by
  ext j
  simp only [wind,change,WithLp.ofLp_toLp,PiLp.sub_apply,max_eq_left ht,
    max_eq_left (add_nonneg s.coe_nonneg ht),max_eq_left s.coe_nonneg]
  exact increment_tail (z := fun v => U v x r j)
    ((continuous_subtypeVal.matrix_elem r j).comp_continuousOn hc) (fun v hv => hi v hv j) s ht

theorem restart_data (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r)
    (h : AllSums P r (flagCoordinates X r) A)
    (c : ∀ᵐ ω ∂P, ContinuousOn (fun t => A t ω) (Ici 0)) (s : ℝ≥0) :
    (∀ᵐ ω ∂P, Normal.after s X 0 ω ∈ Normal.interior r) ∧
    AllSums P r (flagCoordinates (Normal.after s X) r) (change s A) ∧
    ∀ᵐ ω ∂P, ContinuousOn (fun t => change s A t ω) (Ici 0) := by
  have e : ∀ᵐ ω ∂P, Normal.after s X 0 ω ∈ Normal.interior r := by
    filter_upwards [p.random_nonexit hi] with ω hx
    simpa only [Normal.after,add_zero] using hx s s.coe_nonneg
  have S : AllSums P r (flagCoordinates (Normal.after s X) r) (change s A) := h.restart s.coe_nonneg
  have C : ∀ᵐ ω ∂P, ContinuousOn (fun t => change s A t ω) (Ici 0) := by
    filter_upwards [c] with ω hx
    exact (hx.comp (f := fun t : ℝ => s+t) (by fun_prop)
      fun _ ht => add_nonneg s.coe_nonneg ht).sub continuousOn_const
  exact ⟨e,S,C⟩

theorem flag_increments (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r)
    (h : AllSums P r (flagCoordinates X r) A)
    (c : ∀ᵐ ω ∂P, ContinuousOn (fun t => A t ω) (Ici 0))
    (ha : ∀ t : ℝ≥0, Measurable (A t)) (s : ℝ≥0) :
    let Y := tailPath s (flagWeights X r)
    let B := change s A
    Formula P Y B ∧ Gaussian.Conditional 0 P Y B ∧ Gaussian.ConditionalIncrements 0 P Y B := by
  have q := p.restart s
  obtain ⟨e,S,C⟩ := restart_data p hi h c s
  have M (t : ℝ≥0) : Measurable (change s A t) := (ha (s+t)).sub (ha s)
  exact ⟨flag_formula hn q e S.left C M,(Immersion.gaussian_area hn q e S.left C M).2⟩

end FlagAreas.TwoPoint
