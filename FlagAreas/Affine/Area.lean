module

public import FlagAreas.Affine.Law
public import FlagAreas.PathArea.Continuous

/-! The area limit for every solution of the affine martingale problem. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Construction
open scoped NNReal Matrix.Norms.Operator BigOperators ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Affine

open FlagAreas.Uniqueness

variable {n : ℕ} {r : Fin n} {F : Mat n → ℂ}
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t : ℝ} {A : Set Ω}
variable {Ω' : Type*} [m' : MeasurableSpace Ω'] {Q : Measure Ω'}
    {ℱ' : Filtration ℝ≥0 m'} {V : ℝ → Ω' → Frame n} {B : Set Ω'}
    {Y : ℝ → Ω' → FullFlag n}

open Area PathArea Symmetry

variable {W : FullFlag n}

theorem initial_map [IsProbabilityMeasure P] (hi : ∀ᵐ x ∂P, X 0 x = W) (r : Fin n) :
    P.map (coordinates X r 0) = Measure.dirac (Affine.coord r W) := by
  have he : coordinates X r 0 =ᵐ[P] fun _ => Affine.coord r W :=
    hi.mono fun _ hx => congrArg (Affine.coord r) hx
  rw [Measure.map_congr he]
  simp

theorem same_path [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (p : FlagDiffusion P ℱ r X) (q : FlagDiffusion Q ℱ' r Y)
    (hi : ∀ᵐ x ∂P, X 0 x = W) (hj : ∀ᵐ y ∂Q, Y 0 y = W) :
    P.map (flagPath (lift r X)) = Q.map (flags Y) := by
  rw [Measure.map_congr (lift_flags p)]
  exact flag_law p q ((initial_map hi r).trans (initial_map hj r).symm)

def functional (a : Selection n) (r : Fin n) (X : ℝ → Ω → FullFlag n) (t : ℝ) (x : Ω) :=
  area a r t (flagPath (lift r X) x)

theorem read [IsProbabilityMeasure P] (p : FlagDiffusion P ℱ r X) {a : Selection n}
    (h : Realizes (P.map (flagPath (lift r X))) r a) :
    (∀ t, Measurable (functional a r X t)) ∧
    (∀ t : ℝ≥0, Measurable[ℱ t] (functional a r X t)) ∧
    (∀ᵐ x ∂P, Continuous (fun t => functional a r X t x)) ∧
    AllSums P r (flagCoordinates X r) (functional a r X) := by
  have q := lift_cont p
  obtain ⟨hc,hs⟩ := h.read q
  refine ⟨fun t => (area_meas a r t).comp (flagPath_meas q),area_adapted a r q,hc,?_⟩
  intro T ht M b j
  apply (hs T ht M b j).congr_left
  intro k
  filter_upwards [lift_spec p] with x hx
  apply partitionSum_congr b M ht
  intro t h
  simp only [flagCoordinates,(hx t h.1).2.1]

theorem area_limit (hn : 2 ≤ n) (P : ProbabilityMeasure Ω)
    (p : FlagDiffusion P ℱ r X) (hi : ∀ᵐ x ∂(P : Measure Ω), X 0 x = W) :
    ∃ a : Selection n, let A := functional a r X
      (∀ t, Measurable (A t)) ∧ (∀ t : ℝ≥0, Measurable[ℱ t] (A t)) ∧
      (∀ᵐ x ∂(P : Measure Ω), Continuous (fun t => A t x)) ∧
      AllSums P r (flagCoordinates X r) A ∧
      Tendsto (fun t => P.map (fun x => t⁻¹ • A t x)) atTop (𝓝 (limitLaw n)) := by
  obtain ⟨V,rfl⟩ := flag_surjective W
  obtain ⟨x,hx,hx'⟩ := (hi.and p.interior).exists
  have hv : InChart V r := by
    intro j he
    have H := hx' 0 le_rfl j
    simp [hx,flag_weights,weights,he] at H
  have : NeZero n := ⟨by omega⟩
  obtain ⟨Q,U,q,i,hq⟩ := matrix_solution V horizontalDir_skew
  have hj : ∀ᵐ x ∂(Q : Measure _), projection U 0 x = flag V :=
    i.mono fun _ hy => congrArg flag hy
  have hl : (P : Measure Ω).map (flagPath (lift r X)) = (Q : Measure _).map (flagPath U) :=
    same_path p (horizontal_projection hn hv q i hq) hi hj
  obtain ⟨a,ha⟩ := reference hn hv Q q i hq
  have H := ha.toRealizes
  rw [ProbabilityMeasure.toMeasure_map,← hl] at H
  obtain ⟨hm,had,hc,hs⟩ := read p H
  refine ⟨a,hm,had,hc,hs,ha.limit.congr' ?_⟩
  filter_upwards with t
  apply Subtype.ext
  change ((Q : Measure _).map (flagPath U)).map _ = _
  rw [← hl,scale_map (lift_cont p)]
  rfl

end FlagAreas.Affine
