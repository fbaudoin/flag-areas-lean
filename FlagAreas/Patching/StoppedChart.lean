module

public import FlagAreas.Patching.Stopping

/-! Local chart tests after stopping. Only the stopped target needs a bound. -/

open Filter Topology MeasureTheory Set
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Patching

variable {Ω E : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t a b T C : ℝ} {Y F G : ℝ → Ω → ℂ}
    {τ : Ω → ℝ} {A : Set Ω} {X : ℝ → Ω → E}

theorem after_of_steps
    (step : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      ∃ v, Step P ℱ a b v ∧ v =ᵐ[P] fun x => Y b x - Y a x)
    (hs : 0 ≤ s) (ha : MeasurableSet[ℱ s.toNNReal] A) (hab : a ≤ b) (ht : b ≤ T) :
    ∃ v, Step P ℱ a b v ∧ v =ᵐ[P] fun ω =>
      after s A Y b ω - after s A Y a ω := by
  classical
  simp_rw [after_diff]
  rcases le_total b s with h|h
  · exact ⟨fun _ => 0,Step.zero,by simp [max_eq_left h,max_eq_left (hab.trans h)]⟩
  rw [max_eq_right h]
  obtain ⟨v,hv,he⟩ := step _ _ (le_max_of_le_left hs) (max_le h hab) ht
  have K := hv.select Step.zero (max_le h hab)
    (ℱ.mono (Real.toNNReal_mono (le_max_left s a)) _ ha)
  refine ⟨_,⟨K.meas,K.int,fun e hm => K.mean e
    (ℱ.mono (Real.toNNReal_mono (le_max_right s a)) _ hm)⟩,?_⟩
  filter_upwards [he] with ω hω
  by_cases hx : ω ∈ A <;> simp [hx,hω]

theorem Past.mem (h : Past ℱ τ) (x : Ω) (ht : t ∈ Icc 0 T) :
    min t (τ x) ∈ Icc 0 T := ⟨le_min ht.1 (h.nonneg x),(min_le_left _ _).trans ht.2⟩

theorem Past.cont (h : Past ℱ τ) {x : Ω}
    (hc : ContinuousOn (fun s => Y s x) (Icc 0 T)) :
    ContinuousOn (fun s => stopped τ Y s x) (Icc 0 T) :=
  hc.comp (continuous_id.min continuous_const).continuousOn (fun _ ht => h.mem x ht)

variable [IsProbabilityMeasure P] [MetricSpace E]

theorem LocalChart.stopped_patch {x : E} (h : LocalChart P ℱ X F G x)
    (past : Past ℱ τ) (hs : 0 ≤ s) (ht : s ≤ T) (ha : MeasurableSet[ℱ s.toNNReal] A)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t => G t ω) (Ici 0))
    (hx : ∀ᵐ ω ∂P, ContinuousOn (fun s => X s ω) (Icc 0 T)) :
    ∃ S : Set E, IsOpen S ∧ x ∈ S ∧
      Patch P ℱ T X (after s A (stopped τ (compensated F G))) S := by
  obtain ⟨δ,f,g,hd,p,hb,hg,hf,he⟩ := h
  have ht0 := hs.trans ht
  obtain ⟨_,K,H⟩ := hb T ht0
  have hcont := (hf.and hg).mono fun _ hw =>
    (comp_continuous hw.1 hw.2).mono (show Icc 0 T ⊆ Ici 0 from Icc_subset_Ici_self)
  have st (a b : ℝ) := past.step (a := a) (b := b) (Y := compensated f g)
    (fun _ _ h₁ h₂ h₃ => local_step p h₁ h₂ h₃ H) H hcont
  obtain ⟨u,hu,hm⟩ := steps_gain (Y := after s A (stopped τ (compensated f g))) ht0
    (add_nonneg K K) (fun _ _ hab ht' => after_of_steps st hs ha hab ht')
    (H.mono fun ω hw => after_bound hs ht K (fun _ h' => hw _ (past.mem ω h')))
    (hcont.mono fun _ hw => after_cont hs ht (past.cont hw))
  refine ⟨Metric.ball x (δ/2),Metric.isOpen_ball,Metric.mem_ball_self (by positivity),u,hu,?_⟩
  filter_upwards [hm,he,hx,hc,hg] with ω hmω heω hxω hG hg'
  filter_upwards [mesh_small ht0 hxω (half_pos hd)] with N hN
  intro j hj hstart
  have hj1 := sample_mono ht0 N j
  rw [hmω N j hj,after_diff,after_diff]
  by_cases hw : ω ∈ A
  · rw [indicator_of_mem hw,indicator_of_mem hw]
    rcases le_total (sample T N (j+1)) s with hle|hle
    · rw [max_eq_left hle,max_eq_left (hj1.trans hle),sub_self,sub_self]
    rw [max_eq_right hle]
    unfold stopped
    have hab := max_le hle hj1
    rcases le_total (τ ω) (max s (sample T N j)) with hearly|hlate
    · rw [min_eq_right (hearly.trans hab),min_eq_right hearly,sub_self,sub_self]
    rw [min_eq_left hlate]
    have D := centered_diff (le_max_of_le_left hs) (le_min hab hlate) hG hg'
      (fun r hr => heω r (hs.trans ((le_max_left _ _).trans hr.1)) (by
        have hr' : r ∈ Icc (sample T N j) (sample T N (j+1)) :=
          ⟨(le_max_right _ _).trans hr.1,hr.2.trans (min_le_left _ _)⟩
        exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hN j hj r hr')
          (Metric.mem_ball.mp hstart)).trans_eq (add_halves δ))))
    simpa only [centered,sub_sub_sub_cancel_right] using D
  · simp [hw]

omit [IsProbabilityMeasure P] in
theorem Past.adapted (past : Past ℱ τ) (hy : Observed ℱ Y) (ha : 0 ≤ a)
    (hab : a ≤ b) (k : ℕ) :
    Measurable[ℱ b.toNNReal] (fun x => Y (cut a b (τ x) k) x) := by
  induction k generalizing a b with
  | zero =>
    simp only [cut,apply_ite Y,ite_apply]
    exact Measurable.ite (ℱ.mono (Real.toNNReal_mono hab) _ (past.before a ha))
      ((hy a ha).mono (ℱ.mono (Real.toNNReal_mono hab)) le_rfl) (hy b (ha.trans hab))
  | succ k ih =>
    have h₁ : a ≤ (a+b)/2 := by linarith
    have h₂ : (a+b)/2 ≤ b := by linarith
    simp only [cut,apply_ite Y,ite_apply]
    exact Measurable.ite (ℱ.mono (Real.toNNReal_mono h₂) _ (past.before _ (ha.trans h₁)))
      ((ih ha h₁).mono (ℱ.mono (Real.toNNReal_mono h₂)) le_rfl) (ih (ha.trans h₁) h₂)

omit [IsProbabilityMeasure P] in
theorem Past.version (past : Past ℱ τ) (hy : Observed ℱ Y)
    (hc : ∀ᵐ x ∂P, ContinuousOn (fun t => Y t x) (Ici 0)) :
    ∃ M : ℝ → Ω → ℂ, (∀ t : ℝ≥0, StronglyMeasurable[ℱ t] (M t)) ∧
      ∀ᵐ x ∂P, ∀ t : ℝ≥0, M t x = stopped τ Y t x := by
  choose v hm he using fun t : ℝ≥0 =>
    limit_version (m := ℱ (t:ℝ).toNNReal) (fun k => past.adapted hy le_rfl t.val_nonneg k)
  refine ⟨fun t => v t.toNNReal,fun t => ?_,?_⟩
  · have H := hm t
    dsimp only
    rw [Real.toNNReal_coe] at H ⊢
    exact H.stronglyMeasurable
  filter_upwards [hc] with x hx t
  rw [Real.toNNReal_coe]
  apply he
  have H := cut_limit t.val_nonneg (τ x)
  rw [max_eq_right (le_min t.val_nonneg (past.nonneg x))] at H
  exact ((hx.mono Icc_subset_Ici_self _ (past.mem x
    (right_mem_Icc.mpr t.val_nonneg))).tendsto.comp H)

variable [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]

theorem stopped_fair (past : Past ℱ τ) (hx : Observed ℱ X)
    (loc : ∀ x, LocalChart P ℱ X F G x)
    (hp : ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Ici 0))
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t => G t ω) (Ici 0))
    (hm : ∀ t : ℝ≥0, StronglyMeasurable[ℱ t] (Y t))
    (he : ∀ᵐ x ∂P, ∀ t : ℝ≥0, Y t x = stopped τ (compensated F G) t x)
    (hC : 0 ≤ C) (hb : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → ‖Y t x‖ ≤ C) :
    Construction.Fair P ℱ Y := by
  have hi (t : ℝ≥0) : Integrable (Y t) P :=
    (integrable_const C).mono' ((hm t).mono (ℱ.le _)).aestronglyMeasurable
      (hb.mono fun _ hw => hw _ t.val_nonneg)
  refine ⟨hm,hi,?_⟩
  intro s t hst A ha
  have ha' : MeasurableSet[ℱ (s:ℝ).toNNReal] A := by rw [Real.toNNReal_coe]; exact ha
  have bound : ∀ᵐ ω ∂P, after s A (stopped τ (compensated F G)) 0 ω = 0 ∧
      ∀ u ∈ Icc 0 (t:ℝ), ‖after s A (stopped τ (compensated F G)) u ω‖ ≤ C+C := by
    filter_upwards [he,hb] with x hx h
    refine ⟨by simp [after],after_bound s.val_nonneg hst hC ?_⟩
    intro u hu
    exact (hx ⟨u,hu.1⟩) ▸ h u hu.1
  have H := (local_mean t.val_nonneg hx univ
    (fun x _ => (loc x).stopped_patch past s.val_nonneg hst ha' hc
      (hp.mono fun _ h => h.mono Icc_subset_Ici_self))
    (hp.mono fun _ h => ⟨h.mono Icc_subset_Ici_self,fun _ _ => mem_univ _⟩)
    (add_nonneg hC hC) bound).2
  have eq : after s A (stopped τ (compensated F G)) t =ᵐ[P] A.indicator (Y t - Y s) := by
    filter_upwards [he] with x h
    by_cases hA : x ∈ A <;> simp [after,hA,max_eq_right (show (s:ℝ) ≤ t from hst),h t,h s]
  have H2 := (integral_congr_ae eq).symm.trans H
  rw [integral_indicator (ℱ.le _ _ ha),
    integral_sub' (hi t).restrict (hi s).restrict,sub_eq_zero] at H2
  exact H2.symm

end FlagAreas.Patching
