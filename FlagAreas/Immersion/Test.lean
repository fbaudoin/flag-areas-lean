module

public import FlagAreas.Immersion.Integral

/-! Transporting continuous generator tests under equality of flag path laws. -/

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

open PathArea FlagAreas.Construction.Dyadic

variable {K L : ℝ → Paths n → ℂ}

def Reads (P : Measure Ω) (X : ℝ → Ω → FullFlag n) (K L : ℝ → Paths n → ℂ)
    (f g : ℝ → Ω → ℂ) : Prop :=
  ∀ᵐ x ∂P, ContinuousOn (fun t => g t x) (Ici 0) ∧
    ∀ t, 0 ≤ t → K t (Affine.flags X x) = f t x ∧ L t (Affine.flags X x) = g t x

variable {f g : ℝ → Ω → ℂ}

omit [IsProbabilityMeasure P] in
theorem Reads.eq (h : Reads P X K L f g) :
    ∀ᵐ x ∂P, ∀ t : ℝ≥0, corrected K L t (Affine.flags X x) = compensated f g t x := by
  filter_upwards [h] with x hx t
  have hc : ContinuousOn (fun s => L s (Affine.flags X x)) (Ici 0) :=
    hx.1.congr fun s hs => (hx.2 s hs).2
  rw [corrected,(hx.2 t t.val_nonneg).1,sumDrift_eq _ hc t,compensated]
  have H : (fun s => L (max s 0) (Affine.flags X x)) = fun s => g (max s 0) x :=
    funext fun _ => (hx.2 _ (le_max_right _ _)).2
  unfold accumulated
  rw [H]

theorem Reads.fair (h : Reads P X K L f g) (p : Diffusion P ℱ X)
    (hk : Past K) (hl : Past L) (loc : LocalTest P ℱ f g) (b : BoundedTest P f g) :
    Fair P ℱ (fun t => corrected K L t ∘ Affine.flags X) := by
  refine ⟨fun t => ((hk.corrected hl).adapted p t).stronglyMeasurable,?_,?_⟩
  · intro t
    exact (loc.mean b t).1.congr (h.eq.mono fun _ hx => (hx t).symm)
  intro s t hst A ha
  have E (u : ℝ≥0) : (∫ x in A, (corrected K L u ∘ Affine.flags X) x ∂P) =
      ∫ x in A, compensated f g u x ∂P :=
    integral_congr_ae (ae_restrict_of_ae (h.eq.mono fun _ hx => hx u))
  rw [E,E]
  exact (Uniqueness.event_mean loc b (s := (s:ℝ)) s.val_nonneg
    (by rw [Real.toNNReal_coe];exact ha) (show (s:ℝ) ≤ t from hst)).symm

theorem Reads.localTest (h : Reads P X K L f g)
    (hf : Fair P ℱ (fun t => corrected K L t ∘ Affine.flags X)) :
    LocalTest P ℱ f g := by
  refine ⟨fun k _ => k,.of_forall fun _ => tendsto_natCast_atTop_atTop,
    _,fun k => (hf.stop k).martingale,?_⟩
  exact h.eq.mono fun _ hx k t => hx (min t k)

theorem transfer [NeZero n] {a b : ℝ → Γ → ℂ}
    (p : Diffusion P ℱ X) (q : Diffusion Q 𝒢 Y) (hi : P.map (X 0) = Q.map (Y 0))
    (hk : Past K) (hl : Past L)
    (hx : Reads P X K L f g) (hy : Reads Q Y K L a b)
    (loc : LocalTest Q 𝒢 a b) (hb : BoundedTest Q a b) : LocalTest P ℱ f g :=
  hx.localTest (transport p q hi (hk.corrected hl) (hy.fair q hk hl loc hb))

end FlagAreas.Immersion
