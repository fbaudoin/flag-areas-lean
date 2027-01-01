module

public import FlagAreas.Immersion.Density

/-! Transporting martingales that are measurable functionals of the flag past. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Immersion

open FlagAreas.Normal FlagAreas.Construction
open scoped ENNReal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

variable {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} {𝒢 : Filtration ℝ≥0 k}
    {Y : ℝ → Γ → FullFlag n} {V' : ℝ → Γ → Frame n}
    {s t : ℝ} {A : Set Ω} {B : Set Γ} {w : Ω → ℝ≥0∞}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open Symmetry PathArea

def Past {E : Type*} [MeasurableSpace E] (K : ℝ → Paths n → E) : Prop :=
  (∀ t : ℝ≥0, Measurable (K t)) ∧ ∀ t : ℝ≥0, ∀ v w : Paths n,
    (∀ s, s ≤ t → v s = w s) → K t v = K t w

omit [IsProbabilityMeasure P] in
theorem Past.adapted {E : Type*} [MeasurableSpace E] {K : ℝ → Paths n → E}
    (h : Past K) (p : Diffusion P ℱ X) (t : ℝ≥0) :
    Measurable[ℱ t] (K t ∘ Affine.flags X) := by
  have E : K t ∘ Affine.flags X = K t ∘ Normal.segment X (Normal.elapsed t) := by
    funext x
    apply h.2
    intro s hs
    simp only [Affine.flags,Normal.segment,Normal.elapsed,min_eq_left (show (s:ℝ) ≤ t from hs)]
  rw [E]
  exact (h.1 t).comp (clip_seen p t)

theorem transport [NeZero n] (p : Diffusion P ℱ X) (q : Diffusion Q 𝒢 Y)
    (hi : P.map (X 0) = Q.map (Y 0)) {K : ℝ → Paths n → ℂ} (h : Past K)
    (hq : Fair Q 𝒢 (fun t => K t ∘ Affine.flags Y)) :
    Fair P ℱ (fun t => K t ∘ Affine.flags X) := by
  refine ⟨fun t => (h.adapted p t).stronglyMeasurable,?_,?_⟩
  · intro t
    rw [← integrable_map_measure (h.1 t).aestronglyMeasurable p.meas.aemeasurable,
      p.law q hi,integrable_map_measure (h.1 t).aestronglyMeasurable q.meas.aemeasurable]
    exact hq.int t
  intro s t hst A ha
  obtain ⟨v,hv,hb,he⟩ := match_event p q hi ha
  have H (u : ℝ≥0) : (∫ x in A, (K u ∘ Affine.flags X) x ∂P) =
      ∫ y, (K u ∘ Affine.flags Y) y ∂Q.withDensity v := by
    simp only [Function.comp_apply]
    rw [← integral_map p.meas.aemeasurable (h.1 u).aestronglyMeasurable,he,
      integral_map q.meas.aemeasurable (h.1 u).aestronglyMeasurable]
  rw [H,H]
  exact martingale_mean hv hb hq.martingale hst

end FlagAreas.Immersion
