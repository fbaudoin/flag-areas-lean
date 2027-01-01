module

public import FlagAreas.Normal.Stationary

/-! Feller operators for the flag diffusion and their conditional expectation identity. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

variable {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} {𝒢 : Filtration ℝ≥0 k}
    {V' : ℝ → Γ → Frame n} {s t u : ℝ} {A : Set Ω} {g : FullFlag n → ℂ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def heat (Q : Measure Γ) (V' : ℝ → Γ → Frame n) (t : ℝ) (g : FullFlag n → ℂ)
    (W : FullFlag n) := ∫ y, g (act (V' t y) W) ∂Q

theorem heat_cont (q : ContinuousFrame Q 𝒢 V') (hg : Continuous g) :
    ContinuousOn (fun a : ℝ × FullFlag n => heat Q V' a.1 g a.2) (Ici 0 ×ˢ univ) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  refine continuousOn_of_dominated (bound := fun _ => C)
    (F := fun a : ℝ × FullFlag n => fun y => g (act (V' a.1 y) a.2))
    ?_ (fun _ _ => Eventually.of_forall fun _ => hC _ trivial) (integrable_const _) ?_
  · intro a ha
    have H := (hg.comp (joint n)).measurable.comp
      ((observed q ha.1).prodMk (measurable_const (a := a.2)))
    exact H.aestronglyMeasurable
  filter_upwards [q.paths] with y hy
  have H : ContinuousOn (fun a : ℝ × FullFlag n => V' a.1 y) (Ici 0 ×ˢ univ) :=
    hy.comp (f := Prod.fst) continuous_fst.continuousOn fun _ h => h.1
  have K := (hg.comp (joint n)).comp_continuousOn (H.prodMk continuous_snd.continuousOn)
  exact K

theorem feller (q : ContinuousFrame Q 𝒢 V') (ht : 0 ≤ t) (hg : Continuous g) :
    Continuous (heat Q V' t g) :=
  (heat_cont q hg).comp_continuous (f := fun W => (t,W))
    (continuous_const.prodMk continuous_id) fun _ => ⟨ht,trivial⟩

theorem heat_zero (h0 : ∀ᵐ y ∂Q, V' 0 y = 1) (g : FullFlag n → ℂ) :
    heat Q V' 0 g = g := by
  funext W
  unfold heat
  have E : (fun y => g (act (V' 0 y) W)) =ᵐ[Q] fun _ => g W :=
    h0.mono fun _ hy => by simp [hy,act]
  rw [integral_congr_ae E,integral_const,probReal_univ,one_smul]

theorem Diffusion.markov (p : Diffusion P ℱ X) (q : ContinuousFrame Q 𝒢 V')
    (hq : MatrixProblem direction Q 𝒢 V') (h0 : ∀ᵐ y ∂Q, V' 0 y = 1)
    (hs : 0 ≤ s) (hA : MeasurableSet[ℱ s.toNNReal] A) (ht : 0 ≤ t) (hg : Continuous g) :
    (∫ x in A, g (X (s+t) x) ∂P) = ∫ x in A, heat Q V' t g (X s x) ∂P := by
  have he := p.transition q hq h0 hs hA (le_add_of_nonneg_right ht)
  rw [add_sub_cancel_left] at he
  rw [← integral_map (p.observed (add_nonneg hs ht)).aemeasurable hg.aestronglyMeasurable,
    he,← average_eq p q hg A hs ht,average,
    show Prod.fst ⁻¹' A = A ×ˢ (univ : Set Γ) by ext; simp,← Measure.prod_restrict,
    Measure.restrict_univ]
  have hi := (pair_int p q hg hs ht).restrict (s := A ×ˢ (univ : Set Γ))
  rw [← Measure.prod_restrict,Measure.restrict_univ] at hi
  exact integral_prod _ hi

theorem Diffusion.expect (p : Diffusion P ℱ X) (hi : ∀ᵐ x ∂P, X 0 x = W)
    (q : ContinuousFrame Q 𝒢 V') (hq : MatrixProblem direction Q 𝒢 V')
    (h0 : ∀ᵐ y ∂Q, V' 0 y = 1) (ht : 0 ≤ t) (hg : Continuous g) :
    (∫ x, g (X t x) ∂P) = heat Q V' t g W := by
  have H := p.markov q hq h0 le_rfl MeasurableSet.univ ht hg
  rw [Measure.restrict_univ,zero_add] at H
  rw [H,integral_congr_ae (show (fun x => heat Q V' t g (X 0 x)) =ᵐ[P]
    fun _ => heat Q V' t g W from hi.mono fun _ hx => congrArg _ hx),
    integral_const,probReal_univ,one_smul]

theorem semigroup [NeZero n] (q : ContinuousFrame Q 𝒢 V')
    (hq : MatrixProblem direction Q 𝒢 V') (h0 : ∀ᵐ y ∂Q, V' 0 y = 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hg : Continuous g) :
    heat Q V' (s+t) g = heat Q V' s (heat Q V' t g) := by
  funext W
  obtain ⟨P,X,p,hi⟩ := exists_diffusion W
  have H := p.markov q hq h0 hs MeasurableSet.univ ht hg
  rw [Measure.restrict_univ,p.expect hi q hq h0 (add_nonneg hs ht) hg,
    p.expect hi q hq h0 hs (feller q ht hg)] at H
  exact H

end FlagAreas.Normal
