module

public import FlagAreas.Manuscript.Sphere
public import FlagAreas.Doob.Unique
public import FlagAreas.Reduced.Heat

/-! The unnumbered argument after the last lemma of §5. The denominator
is the intrinsic heat kernel relative to normalized Berger volume. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Geometry FlagAreas.Dirichlet
open FlagAreas.JacobiProcess FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Manuscript

open Surface (Sphere)
open BergerMetric (position)
open Period (WindingIndex)

variable {n : ℕ} {z : Sphere (n+1)} {b t : ℝ} {x y : Coord (n+1)}

def radialDensity (t : ℝ) (x y : Coord (n+1)) :=
  Reduced.heat (shapes 0) (Reduced.drop x) (Reduced.drop y) (2*t)

theorem radialDensity_eq (hn : 0 < n) (hx : inside x) (hy : inside y) (ht : 0 < t) :
    radialDensity t x y = Spectral.transition 0 x y t := by
  rw [radialDensity,Reduced.heat,Reduced.lift_drop hx.2,Reduced.lift_drop hy.2,
    matrix_time _ hn hx.simplex hy.simplex ht]

def angle (k : WindingIndex n) : State n := WithLp.toLp 2 fun i => 2 * π * (k i : ℝ)

theorem angle_eq (k : WindingIndex n) : angle k = Bridge.radians (Period.grid k) := by
  ext i
  simp [angle,Bridge.radians,Period.grid]

/-- Probability of the vector k of winding numbers in the return bridge. -/
def bridgeProbability (b t : ℝ) (z : Sphere (n+1)) (k : WindingIndex (n+1)) :=
  let x := masses (position z)
  (2*π)^(n+1) * radialDensity t x x * Bridge.pdf b t x x (angle k) /
    BergerMetric.heat b t z z

theorem initial_inside (hne : ∀ i, position z i ≠ 0) : inside (masses (position z)) :=
  ⟨fun i => pow_pos (norm_pos_iff.mpr (hne i)) _,BergerMetric.sphere z⟩

theorem bridgeProbability_eq (hn : 0 < n) (hb : 0 < b) (ht : 0 < t)
    (hne : ∀ i, position z i ≠ 0) :
    bridgeProbability b t z = Period.loopWeight b t (masses (position z)) := by
  have hx := initial_inside hne
  funext k
  simp only [bridgeProbability,radialDensity_eq hn hx hx ht,angle_eq,BergerMetric.heat,
    GlobalHeat.regular_formula (by omega : 2 ≤ n+1) hb.ne' ht
      (show position z ∈ Surface.regularSphere _ from hx)
      (show position z ∈ Surface.regularSphere _ from hx),
    Surface.kernel,Loop.step_self hne,Period.loopWeight,Bridge.turns]

theorem bridge_probability (hn : 0 < n) (hb : 0 < b) (ht : 0 < t)
    (hne : ∀ i, position z i ≠ 0) :
    0 < BergerMetric.heat b t z z ∧ (∀ k, 0 ≤ bridgeProbability b t z k) ∧
      HasSum (bridgeProbability b t z) 1 := by
  rw [bridgeProbability_eq hn hb ht hne]
  exact ⟨BergerMetric.positive (by omega) hb.ne' ht z z,
    Period.loop_probability (by omega) hb.ne' ht (initial_inside hne)⟩

/-- Line 1213. Existence of a bridge returning to the specified point,
with the Doob laws on every proper initial segment and all atom probabilities. -/
theorem bridge_exists (hn : 0 < n) (hb : 0 < b) (ht : 0 < t)
    (hne : ∀ i, position z i ≠ 0) :
    ∃ (R : ProbabilityMeasure (Pinned.Path (n+1))) (Q : ProbabilityMeasure (Pinned.SamplePair (n+1))),
      Pinned.Source b (position z) R ∧ Pinned.LoopLaw Q b t (position z) ∧
      (∀ s : ℝ, 0 ≤ s → s < t → (Q : Measure _).map (Doob.observed (t/2) s) =
        (Doob.weighted b t s (position z) R).map (Doob.history s)) ∧
      ∀ k, (Q : Measure _).real {ω | wind (Pinned.loop (t/2)) t ω = angle k} =
        bridgeProbability b t z k := by
  obtain ⟨R,p,g⟩ := Doob.sphere (by omega) hb.ne' (BergerMetric.sphere z) hne
  obtain ⟨Q,h,e⟩ := g t ht
  refine ⟨R,Q,p,h,e,fun k => ?_⟩
  rw [angle_eq,bridgeProbability_eq hn hb ht hne]
  exact h.formula k

theorem bridge_winding {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R : Measure (Pinned.Path (n+1))} [IsProbabilityMeasure R]
    {X : ℝ → Ω → Row (n+1)}
    (hn : 0 < n) (hb : 0 < b) (ht : 0 < t) (hne : ∀ i, position z i ≠ 0)
    (p : Pinned.Source b (position z) R) (hx : ∀ᵐ ω ∂P, X t ω = position z)
    (hm : ∀ s, 0 ≤ s → s ≤ t → Measurable (X s))
    (he : ∀ s, 0 ≤ s → s < t →
      P.map (Doob.segment X s) = (Doob.weighted b t s (position z) R).map (Doob.history s))
    (k : WindingIndex (n+1)) :
    P.real {ω | wind X t ω = angle k} = bridgeProbability b t z k := by
  rw [angle_eq,bridgeProbability_eq hn hb ht hne]
  exact Doob.winding (by omega) hb.ne' ht (initial_inside hne) p hx hm he k

end FlagAreas.Manuscript
