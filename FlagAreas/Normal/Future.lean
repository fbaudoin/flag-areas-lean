module

public import FlagAreas.Normal.Balance

/-! Conditional probabilities of events in later flag observations. -/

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

open scoped ENNReal

variable {B : Set Ω} {D E : Set (FullFlag n)}

def applyKernel (ν : Measure (Frame n)) (f : FullFlag n → ℝ≥0∞) (W : FullFlag n) :=
  ∫⁻ V, f (act V W) ∂ν

theorem kernel_meas (ν : Measure (Frame n)) [IsProbabilityMeasure ν]
    {f : FullFlag n → ℝ≥0∞} (hf : Measurable f) :
    Measurable (applyKernel ν f) :=
  (hf.comp (action_meas n)).lintegral_prod_right'

theorem evolve_lintegral (ν : Measure (Frame n)) [IsProbabilityMeasure ν]
    (μ : Measure (FullFlag n)) [IsFiniteMeasure μ] {f : FullFlag n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ W, f W ∂evolve μ ν) = ∫⁻ W, applyKernel ν f W ∂μ := by
  rw [evolve,lintegral_map hf (action_meas n)]
  exact lintegral_prod _ (hf.comp (action_meas n)).aemeasurable

def Future (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (X : ℝ → Ω → FullFlag n)
    (t : ℝ) (B : Set Ω) : Prop :=
  ∃ f : FullFlag n → ℝ≥0∞, Measurable f ∧
    ∀ A, MeasurableSet[ℱ t.toNNReal] A →
      P (A ∩ B) = ∫⁻ x in A, f (X t x) ∂P

omit [IsProbabilityMeasure P] in
theorem future_univ (t : ℝ) : Future P ℱ X t univ := by
  refine ⟨fun _ => 1,measurable_const,fun A _ => ?_⟩
  simp

omit [IsProbabilityMeasure P] in
theorem Diffusion.seen (p : Diffusion P ℱ X) (hs : 0 ≤ s) (ht : s ≤ t)
    (he : MeasurableSet E) : MeasurableSet[ℱ t.toNNReal] (X s ⁻¹' E) := by
  have H := p.adapted s.toNNReal
  rw [Real.coe_toNNReal _ hs] at H
  exact ℱ.mono (Real.toNNReal_mono ht) _ (H he)

theorem Future.earlier (p : Diffusion P ℱ X) (q : ContinuousFrame Q 𝒢 V')
    (hq : MatrixProblem direction Q 𝒢 V') (hi : ∀ᵐ y ∂Q, V' 0 y = 1)
    (hs : 0 ≤ s) (ht : s ≤ t) (h : Future P ℱ X t B) : Future P ℱ X s B := by
  obtain ⟨f,hf,H⟩ := h
  have : IsProbabilityMeasure (Q.map (V' (t-s))) :=
    (Measure.isProbabilityMeasure_map_iff (observed q (sub_nonneg.mpr ht)).aemeasurable).mpr
      inferInstance
  refine ⟨_,kernel_meas (Q.map (V' (t-s))) hf,?_⟩
  intro A ha
  rw [H A (ℱ.mono (Real.toNNReal_mono ht) _ ha),
    ← lintegral_map hf (p.observed (hs.trans ht)),p.transition q hq hi hs ha ht,
    evolve_lintegral _ _ hf,lintegral_map (kernel_meas _ hf) (p.observed hs)]

omit [IsProbabilityMeasure P] in
theorem Future.add (p : Diffusion P ℱ X) (hs : 0 ≤ s) (he : MeasurableSet E)
    (h : Future P ℱ X s B) : Future P ℱ X s (X s ⁻¹' E ∩ B) := by
  obtain ⟨f,hf,H⟩ := h
  refine ⟨E.indicator f,hf.indicator he,?_⟩
  intro A ha
  rw [← inter_assoc,H _ (ha.inter (p.seen hs le_rfl he))]
  simp only [← indicator_comp_right]
  rw [lintegral_indicator (p.observed hs he),
    Measure.restrict_restrict (p.observed hs he),inter_comm]
  rfl

omit [IsProbabilityMeasure P] in
theorem future_density (p : Diffusion P ℱ X) (ht : 0 ≤ t)
    {f : FullFlag n → ℝ≥0∞} (hf : Measurable f)
    (h : ∀ A, MeasurableSet[ℱ t.toNNReal] A → P (A ∩ B) = ∫⁻ x in A, f (X t x) ∂P) :
    (P.restrict B).map (X t) = (P.map (X t)).withDensity f := by
  ext E he
  rw [Measure.map_apply (p.observed ht) he,Measure.restrict_apply (p.observed ht he),
    h _ (p.seen ht le_rfl he),withDensity_apply _ he,
    Measure.restrict_map (p.observed ht) he,lintegral_map hf (p.observed ht)]

theorem kernel_event (ν : Measure (Frame n)) [IsProbabilityMeasure ν]
    (μ : Measure (FullFlag n)) [IsFiniteMeasure μ] (he : MeasurableSet E) :
    evolve μ ν E = ∫⁻ W, applyKernel ν (E.indicator (fun _ => 1)) W ∂μ := by
  rw [← evolve_lintegral ν μ (measurable_const.indicator he),lintegral_indicator he]
  simp

theorem terminal_event (p : Diffusion P ℱ X) (q : ContinuousFrame Q 𝒢 V')
    (hq : MatrixProblem direction Q 𝒢 V') (hi : ∀ᵐ y ∂Q, V' 0 y = 1)
    (hs : 0 ≤ s) (ht : s ≤ t) (he : MeasurableSet E) :
    (P.restrict (X t ⁻¹' E)).map (X s) =
      (P.map (X s)).withDensity (applyKernel (Q.map (V' (t-s))) (E.indicator (fun _ => 1))) := by
  have : IsProbabilityMeasure (Q.map (V' (t-s))) :=
    (Measure.isProbabilityMeasure_map_iff (observed q (sub_nonneg.mpr ht)).aemeasurable).mpr
      inferInstance
  apply future_density p hs (kernel_meas _ (measurable_const.indicator he))
  intro A ha
  have H := congrArg (fun μ : Measure (FullFlag n) => μ E) (p.transition q hq hi hs ha ht)
  change (P.restrict A).map (X t) E = _ at H
  rw [Measure.map_apply (p.observed (hs.trans ht)) he,
    Measure.restrict_apply (p.observed (hs.trans ht) he),inter_comm] at H
  rw [H,kernel_event _ _ he,lintegral_map (kernel_meas _ (measurable_const.indicator he))
    (p.observed hs)]

theorem swap_marginal [NeZero n] (p : Diffusion P ℱ X) (h : P.map (X 0) = volume n)
    (hs : 0 ≤ s) (ht : s ≤ t) (he : MeasurableSet E) :
    (P.restrict (X s ⁻¹' E)).map (X t) = (P.restrict (X t ⁻¹' E)).map (X s) := by
  ext D hd
  have H := p.reversible h hs (sub_nonneg.mpr ht)
  rw [add_sub_cancel] at H
  have hm := p.observed hs
  have hn := p.observed (hs.trans ht)
  have K := congrArg (fun μ : Measure (FullFlag n × FullFlag n) => μ (D ×ˢ E)) H.symm
  rw [Measure.map_apply hn hd,Measure.map_apply hm hd,
    Measure.restrict_apply (hn hd),Measure.restrict_apply (hm hd)]
  simpa only [Measure.map_apply (hn.prodMk hm) (hd.prod he),
    Measure.map_apply (hm.prodMk hn) (hd.prod he)] using! K

theorem Future.reverse [NeZero n] (p : Diffusion P ℱ X) (h : P.map (X 0) = volume n)
    (q : ContinuousFrame Q 𝒢 V') (hq : MatrixProblem direction Q 𝒢 V')
    (hi : ∀ᵐ y ∂Q, V' 0 y = 1) (hs : 0 ≤ s) (ht : s ≤ t) (hb : Future P ℱ X t B) :
    (P.restrict B).map (X s) =
      evolve ((P.restrict B).map (X t)) (Q.map (V' (t-s))) := by
  obtain ⟨f,hf,H⟩ := hb
  have : IsProbabilityMeasure (Q.map (V' (t-s))) :=
    (Measure.isProbabilityMeasure_map_iff (observed q (sub_nonneg.mpr ht)).aemeasurable).mpr
      inferInstance
  ext E he
  have km := kernel_meas (Q.map (V' (t-s))) (measurable_const.indicator he :
    Measurable (E.indicator (fun _ => (1:ℝ≥0∞))))
  rw [Measure.map_apply (p.observed hs) he,Measure.restrict_apply (p.observed hs he),
    H _ (p.seen hs ht he),← lintegral_map hf (p.observed (hs.trans ht)),
    swap_marginal p h hs ht he,terminal_event p q hq hi hs ht he,
    lintegral_withDensity_eq_lintegral_mul _ km hf,kernel_event _ _ he,
    future_density p (hs.trans ht) hf H,lintegral_withDensity_eq_lintegral_mul _ hf km,
    p.stationary h hs,p.stationary h (hs.trans ht),mul_comm]

end FlagAreas.Normal
