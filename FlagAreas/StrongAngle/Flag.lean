module

public import FlagAreas.StrongAngle.Main

/-! Comparison with horizontal flag areas and the long-time limit. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.StrongAngle

open ProbabilityTheory
open SkewProduct (together)
variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Coord n} {B : Noise n Ω}
    {s t : ℝ} [IsProbabilityMeasure P] {c : Rates n}

open StrongRadial (History lower)
variable {Γ : Type*} [m' : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 m'} {Y : Noise n Γ} {Z : ℝ → Γ → Coord n}
    {A : ℝ → Ω → State n} {D : ℝ → Γ → State n}


open scoped FlagAreas.Normal

theorem Solution.flag (p : Solution P ℱ X B (off n) A)
    {W : ℝ → Γ → FullFlag n} {U : ℝ → Γ → Frame n} {C : Noise n Γ} {r : Fin n}
    (h : Immersion.System Q 𝒢 r W D U C Y)
    (init : Q.map (flagWeights W r 0) = P.map (X 0)) :
    Q.map (joint (flagWeights W r) D) = P.map (joint X A) := by
  have q : Solution Q 𝒢 (massPath (rowPath U r)) Y (off n) (wind (rowPath U r)) :=
    ⟨StrongRadial.of_polar h.matrix.continuous h.polar,of_polar h.matrix.continuous h.polar⟩
  have e : ∀ᵐ x ∂Q, ∀ t, 0 ≤ t →
      flagWeights W r t x = massPath (rowPath U r) t x := by
    filter_upwards [h.lift] with x hx t ht
    rw [flagWeights,← (hx t ht).2.1,Geometry.projection,flag_weights]
    rfl
  refine Eq.trans (Measure.map_congr ?_) (p.law q ((Measure.map_congr ?_).trans init))
  · filter_upwards [e,h.lift] with x he hx
    exact Prod.ext (funext fun t => he t t.coe_nonneg)
      (funext fun t => (hx t t.coe_nonneg).2.2.1)
  exact e.mono fun _ hx => (hx 0 le_rfl).symm

theorem Solution.reference [NeZero n] (p : Solution P ℱ X B (off n) A)
    (hi : ∀ᵐ x ∂P, Dirichlet.inside (X 0 x)) (r : Fin n) :
    ∃ W, Normal.Diffusion P ℱ W ∧ (∀ᵐ x ∂P, W 0 x ∈ Normal.interior r) ∧
      flagWeights W r 0 =ᵐ[P] X 0 := by
  obtain ⟨U,_,q,_,h⟩ := StrongRadial.reference r p.radial.initial_meas hi p.radial.brownian
  have he : flagWeights (Geometry.projection U) r 0 =ᵐ[P] X 0 := by
    filter_upwards [h] with x hx
    rw [flagWeights,Geometry.projection,flag_weights]
    exact hx
  refine ⟨_,q,?_,he⟩
  filter_upwards [hi,he] with x hx hw
  change ∀ j, 0 < flagWeights (Geometry.projection U) r 0 x j
  rw [hw]
  exact hx.1

theorem Solution.limit (hn : 2 ≤ n) (R : ProbabilityMeasure Ω)
    (p : Solution (R : Measure Ω) ℱ X B (off n) A)
    (hi : ∀ᵐ x ∂(R : Measure Ω), Dirichlet.inside (X 0 x)) :
    Tendsto (fun t => R.map (fun x => t⁻¹ • A t x)) atTop (𝓝 (limitLaw n)) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨W,q,h,h₀⟩ := p.reference hi 0
  obtain ⟨D,U,C,Y,H,_,hd,_,_,L⟩ := Immersion.realize hn R q h
  have e := p.flag H (Measure.map_congr h₀)
  refine L.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  let F := fun z : (ℝ≥0 → Coord n) × (ℝ≥0 → State n) => t⁻¹ • z.2 ⟨t,ht⟩
  have mf : Measurable F := by unfold F; fun_prop
  have hz : Measurable (joint (flagWeights W 0) D) :=
    (Measurable.of_eval fun a => (Normal.pivot_cont 0).measurable.comp
      (q.observed a.coe_nonneg)).prodMk (Measurable.of_eval fun a => (hd a).mono (ℱ.le _) le_rfl)
  have K := congrArg (Measure.map F) e
  rw [Measure.map_map mf hz,Measure.map_map mf p.meas] at K
  exact Subtype.ext K

end FlagAreas.StrongAngle
