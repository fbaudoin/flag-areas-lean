module

public import FlagAreas.TwoPoint.Past

/-! The Cauchy limit persists under conditioning on past events. -/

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
open ProbabilityTheory
open scoped ENNReal

variable {B : Set Ω}

theorem area_limit (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r)
    (h : AllSums P r (flagCoordinates X r) A)
    (c : ∀ᵐ ω ∂P, ContinuousOn (fun t => A t ω) (Ici 0)) :
    Tendsto (fun t => P.toProbabilityMeasure.map (fun ω => t⁻¹ • A t ω)) atTop
      (𝓝 (limitLaw n)) := by
  obtain ⟨a,_,_,hc,hs,hl⟩ := Mixture.area_limit hn P.toProbabilityMeasure (p.random_affine hi)
  have he := Immersion.indistinguishable h.left hs.left c (hc.mono fun _ hx => hx.continuousOn)
  apply hl.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  apply Subtype.ext
  exact Measure.map_congr (he.mono fun _ hx => congrArg (t⁻¹ • ·) (hx t ht).symm)

def conditioned (P : Measure Ω) [IsProbabilityMeasure P] (B : Set Ω)
    (hB : P B ≠ 0) : ProbabilityMeasure Ω := ⟨cond P B,cond_isProbabilityMeasure hB⟩

theorem limit_given_past (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r)
    (h : AllSums P r (flagCoordinates X r) A)
    (c : ∀ᵐ ω ∂P, ContinuousOn (fun t => A t ω) (Ici 0))
    (s : ℝ≥0) (hb : MeasurableSet[ℱ s] B) (hB : P B ≠ 0) :
    Tendsto (fun t => (conditioned P B hB).map (fun ω => t⁻¹ • (A (s+t) ω - A s ω)))
      atTop (𝓝 (limitLaw n)) := by
  obtain ⟨e,S,C⟩ := restart_data p hi h c s
  have : IsProbabilityMeasure (cond P B) := cond_isProbabilityMeasure hB
  have hb' : MeasurableSet[Normal.later ℱ s 0] B := by
    change MeasurableSet[ℱ (s+0)] B
    rwa [add_zero]
  exact area_limit hn (event (p.restart s) hb' hB) (cond_absolutelyContinuous.ae_le e)
    (sums_event S hB) (cond_absolutelyContinuous.ae_le C)

end FlagAreas.TwoPoint
