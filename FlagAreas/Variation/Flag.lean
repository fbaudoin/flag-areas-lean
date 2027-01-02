module

public import FlagAreas.Variation.Complex
public import FlagAreas.Immersion.Reconstruct

/-! The three affine quadratic covariation formulas of §3 on the original flag paths. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Variation

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {M : Mesh T} {r : Fin n} [IsProbabilityMeasure P]

variable {X : ℝ → Ω → FullFlag n}

def coordinates (X : ℝ → Ω → FullFlag n) (r : Fin n) (t : ℝ) (x : Ω) : AffineSpace n :=
  fun p => flagCoordinates X r t x p.1 p.2

def HasBracket (P : Measure Ω) (X : ℝ → Ω → FullFlag n) (r : Fin n)
    (p q : IndexPair n) (C E : End) (F : AffineSpace n → ℂ) : Prop :=
  ∀ T, 0 ≤ T → ∀ M : Mesh T,
    TendstoInMeasure P (bracket C E (fun s x => coordinates X r s x p)
      (fun s x => coordinates X r s x q) M) atTop
      (fun x => ∫ s in (0:ℝ)..T, 2 * F (coordinates X r s x))


theorem identify (hn : 2 ≤ n) (h : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r)
    (p q : IndexPair n) (C E : End) (F : AffineSpace n → ℂ)
    (he : ∀ V : Frame n, InChart V r →
      density r p.1 q.1 p.2 q.2 C E V = 2 * F (ratios r V)) :
    HasBracket P X r p q C E F := by
  obtain ⟨a,g⟩ := Immersion.reconstruct hn h hi
  let U := Immersion.recovered a r X
  have K : Inside P U r := g.projection.mono fun _ hx t ht => (hx t ht).1
  have eq : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → coordinates X r t x = ratios r (U t x) := by
    filter_upwards [g.projection] with x hx t ht
    funext y
    rw [coordinates,flagCoordinates,← (hx t ht).2.1,Geometry.projection,flag_chart]
    rfl
  intro T ht M
  refine TendstoInMeasure.congr (fun N => ?_) ?_
    (complex_limit r p.1 q.1 p.2 q.2 C E g.cont g.problem K (standard_horizontal n) ht M)
  · filter_upwards [eq] with x hx
    unfold bracket
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [hx _ (M.nonneg ht N _),hx _ (M.nonneg ht N _)]
    rfl
  filter_upwards [eq,K] with x hx hk
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le ht] at hs
  dsimp only
  rw [hx s hs.1]
  exact he _ (hk s hs.1)

abbrev direct : End := ContinuousLinearMap.id ℝ ℂ
abbrev conjugate : End := Complex.conjCLE.toContinuousLinearMap

theorem flag (hn : 2 ≤ n) (h : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r) (p q : IndexPair n) :
    HasBracket P X r p q direct conjugate (fun z => mixedCoeff r z p q) ∧
    HasBracket P X r p q direct direct (fun z => pureCoeff z p q) ∧
    HasBracket P X r p q conjugate conjugate (fun z => conj (pureCoeff z p q)) :=
  ⟨identify hn h hi p q _ _ _ (fun V hv => chart_mixed V r hv p q),
    identify hn h hi p q _ _ _ (fun V hv => chart_pure V r hv p q),
    identify hn h hi p q _ _ _ (fun V hv => chart_conj V r hv p q)⟩

theorem after (hn : 2 ≤ n) (h : Normal.Diffusion P ℱ X) (r : Fin n)
    (s : ℝ≥0) (hs : 0 < s) (p q : IndexPair n) :
    let W := Normal.after s X
    HasBracket P W r p q direct conjugate (fun z => mixedCoeff r z p q) ∧
    HasBracket P W r p q direct direct (fun z => pureCoeff z p q) ∧
    HasBracket P W r p q conjugate conjugate (fun z => conj (pureCoeff z p q)) := by
  apply flag hn (h.restart s) _ p q
  filter_upwards [h.entrance] with x hx
  simpa only [Normal.after,add_zero] using hx s hs r

end FlagAreas.Variation
