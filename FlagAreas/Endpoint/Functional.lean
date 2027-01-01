module

public import FlagAreas.Endpoint.Events

/-! Complex weighted expectations on the simplex. -/

open Filter Topology MeasureTheory Set Complex

@[expose] public noncomputable section

namespace FlagAreas.Endpoint

variable {n : ℕ}

structure Functional (L : (Coord n → ℝ) → ℂ) : Prop where
  add : ∀ {f g}, Cone f → Cone g → L (fun x => f x + g x) = L f + L g
  scale : ∀ {f}, Cone f → ∀ c : ℝ, L (fun x => c * f x) = ↑c * L f
  lim : ∀ {f} (F : ℕ → Coord n → ℝ) (C : ℝ), (∀ i, Cone (F i)) →
    (∀ i x, Simplex x → ‖F i x‖ ≤ C) →
    (∀ x, Simplex x → Tendsto (fun i => F i x) atTop (𝓝 (f x))) →
    Tendsto (fun i => L (F i)) atTop (𝓝 (L f))

variable {L K : (Coord n → ℝ) → ℂ}

theorem Functional.ext_event (h : Functional L) (g : Functional K)
    (he : ∀ k, L (power k) = K (power k)) {s : Set (Coord n)} (hs : MeasurableSet s) :
    L (ind s) = K (ind s) := by
  suffices ∀ f, Cone f → L f = K f from this _ (good_of_measurable hs).1
  intro f hf
  induction hf with
  | monomial k => exact he k
  | add h₁ h₂ ih₁ ih₂ => rw [h.add h₁ h₂,g.add h₁ h₂,ih₁,ih₂]
  | scale c _ hf ih => rw [h.scale hf,g.scale hf,ih]
  | lim F C hF hb hl ih =>
    exact tendsto_nhds_unique ((h.lim F C hF hb hl).congr' (.of_forall ih))
      (g.lim F C hF hb hl)

def Positive (z : ℂ) : Prop := 0 ≤ z.re ∧ z.im = 0

theorem Functional.positive_event (h : Functional L) (he : ∀ k, Positive (L (power k)))
    {s : Set (Coord n)} (hs : MeasurableSet s) : Positive (L (ind s)) := by
  suffices ∀ f, Cone f → Positive (L f) from this _ (good_of_measurable hs).1
  intro f hf
  induction hf with
  | monomial k => exact he k
  | add h₁ h₂ ih₁ ih₂ =>
    rw [h.add h₁ h₂]
    exact ⟨add_nonneg ih₁.1 ih₂.1, by simp [ih₁.2,ih₂.2]⟩
  | scale c hc hf ih =>
    rw [h.scale hf]
    exact ⟨by simpa using mul_nonneg hc ih.1,by simp [ih.2]⟩
  | lim F C hF hb hl ih =>
    have H := h.lim F C hF hb hl
    exact ⟨ge_of_tendsto (continuous_re.continuousAt.tendsto.comp H)
      (.of_forall fun i => (ih i).1), tendsto_nhds_unique
        ((continuous_im.continuousAt.tendsto.comp H).congr' (.of_forall fun i => (ih i).2))
        tendsto_const_nhds⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Coord n} {Z : Ω → ℂ}

theorem Cone.meas {f : Coord n → ℝ} (hf : Cone f)
    (hm : Measurable X) (hx : ∀ᵐ ω ∂P, Simplex (X ω)) :
    AEStronglyMeasurable (fun ω => f (X ω)) P := by
  induction hf with
  | monomial k => unfold power; fun_prop
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | scale c _ _ ih => exact aestronglyMeasurable_const.mul ih
  | lim F C _ _ hl ih =>
    exact aestronglyMeasurable_of_tendsto_ae atTop ih (hx.mono fun ω h => hl _ h)

def weighted (P : Measure Ω) (X : Ω → Coord n) (Z : Ω → ℂ) (f : Coord n → ℝ) :=
  ∫ ω, Z ω * ↑(f (X ω)) ∂P

theorem weighted_functional (hm : Measurable X) (hx : ∀ᵐ ω ∂P, Simplex (X ω))
    (hz : Integrable Z P) : Functional (weighted P X Z) := by
  have hi {f : Coord n → ℝ} (hf : Cone f) :
      Integrable (fun ω => Z ω * ↑(f (X ω))) P := by
    obtain ⟨C,hC⟩ := hf.bound
    apply (hz.norm.mul_const C).mono' (hz.aestronglyMeasurable.mul
      (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable (hf.meas hm hx)))
    filter_upwards [hx] with ω h
    change ‖Z ω * ↑(f (X ω))‖ ≤ _
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hC _ h) (norm_nonneg _)
  constructor
  · intro f g hf hg
    simp only [weighted,ofReal_add,mul_add]
    exact integral_add (hi hf) (hi hg)
  · intro f _ c
    rw [weighted,weighted,← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ω => by push_cast; ring)
  · intro f F C hF hb hl
    apply tendsto_integral_of_dominated_convergence (fun ω => ‖Z ω‖ * C)
      (fun i => (hi (hF i)).aestronglyMeasurable) (hz.norm.mul_const C)
    · intro i
      filter_upwards [hx] with ω h
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hb i _ h) (norm_nonneg _)
    · filter_upwards [hx] with ω h
      exact (continuous_ofReal.continuousAt.tendsto.comp (hl _ h)).const_mul _

end FlagAreas.Endpoint
