module

public import FlagAreas.Patching.Glue

/-! Local-to-global test identities on events observed before the increment. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Patching

variable {Ω E : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t T C : ℝ} {F G Y : ℝ → Ω → ℂ}
    {X : ℝ → Ω → E} {A : Set Ω}

def after (s : ℝ) (A : Set Ω) (Y : ℝ → Ω → ℂ) (t : ℝ) (ω : Ω) :=
  A.indicator (fun x => Y (max s t) x - Y s x) ω

omit m in
theorem after_diff (s : ℝ) (A : Set Ω) (Y : ℝ → Ω → ℂ) (a b : ℝ) (ω : Ω) :
    after s A Y b ω - after s A Y a ω =
      A.indicator (fun x => Y (max s b) x - Y (max s a) x) ω := by
  by_cases h : ω ∈ A <;> simp [after,h]

omit m in
theorem after_cont {ω : Ω} (hs : 0 ≤ s) (ht : s ≤ T)
    (hy : ContinuousOn (fun u => Y u ω) (Icc 0 T)) :
    ContinuousOn (fun t => after s A Y t ω) (Icc 0 T) := by
  by_cases h : ω ∈ A
  · simp only [after,indicator_of_mem h]
    exact (hy.comp (continuous_const.max continuous_id).continuousOn
      fun t (h : t ∈ Icc 0 T) => ⟨le_max_of_le_left hs,max_le ht h.2⟩).sub continuousOn_const
  · simp [after,h]; exact continuousOn_const

omit m in
theorem after_bound {ω : Ω} (hs : 0 ≤ s) (ht : s ≤ T)
    (hc : 0 ≤ C) (hy : ∀ u ∈ Icc 0 T, ‖Y u ω‖ ≤ C) :
    ∀ t ∈ Icc 0 T, ‖after s A Y t ω‖ ≤ C+C := by
  intro t h
  by_cases ha : ω ∈ A
  · rw [after,indicator_of_mem ha]
    exact (norm_sub_le _ _).trans (add_le_add
      (hy _ ⟨le_max_of_le_left hs,max_le ht h.2⟩) (hy s ⟨hs,ht⟩))
  · simpa [after,ha] using add_nonneg hc hc

variable [IsProbabilityMeasure P]

theorem after_step (p : LocalTest P ℱ F G) (hs : 0 ≤ s)
    (ha : MeasurableSet[ℱ s.toNNReal] A) {a b : ℝ} (hab : a ≤ b) (ht : b ≤ T)
    (hb : ∀ᵐ ω ∂P, ∀ r ∈ Icc 0 T, ‖compensated F G r ω‖ ≤ C) :
    ∃ v, Step P ℱ a b v ∧ v =ᵐ[P] fun ω =>
      after s A (compensated F G) b ω - after s A (compensated F G) a ω := by
  classical
  simp_rw [after_diff]
  rcases le_total b s with h|h
  · exact ⟨fun _ => 0,Step.zero,by simp [max_eq_left h,max_eq_left (hab.trans h)]⟩
  rw [max_eq_right h]
  obtain ⟨v,hv,he⟩ := local_step p (le_max_of_le_left hs) (max_le h hab) ht hb
  have K := hv.select Step.zero (max_le h hab)
    (ℱ.mono (Real.toNNReal_mono (le_max_left s a)) _ ha)
  refine ⟨_,⟨K.meas,K.int,fun e hm => K.mean e
    (ℱ.mono (Real.toNNReal_mono (le_max_right s a)) _ hm)⟩,?_⟩
  filter_upwards [he] with ω hω
  by_cases hx : ω ∈ A <;> simp [hx,hω]

omit [IsProbabilityMeasure P] in
theorem steps_gain (ht : 0 ≤ T) (hc : 0 ≤ C)
    (step : ∀ a b, a ≤ b → b ≤ T → ∃ v, Step P ℱ a b v ∧
      v =ᵐ[P] fun ω => Y b ω - Y a ω)
    (hb : ∀ᵐ ω ∂P, ∀ r ∈ Icc 0 T, ‖Y r ω‖ ≤ C)
    (hp : ∀ᵐ ω ∂P, ContinuousOn (fun s => Y s ω) (Icc 0 T)) :
    ∃ g : Gain Ω, Fair P ℱ T g ∧ ∀ᵐ ω ∂P, ∀ N j, j < N →
      g N j ω = Y (sample T N (j+1)) ω - Y (sample T N j) ω := by
  have H (N j : ℕ) : ∃ v, j < N → Step P ℱ (sample T N j) (sample T N (j+1)) v ∧
      v =ᵐ[P] fun ω => Y (sample T N (j+1)) ω - Y (sample T N j) ω := by
    by_cases hj : j < N
    · obtain ⟨v, h⟩ := step _ _ (sample_mono ht N j)
        (grid_mem ht (Nat.succ_le_of_lt hj)).2
      exact ⟨v, fun _ => h⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose g h using H
  have he : ∀ᵐ ω ∂P, ∀ N j, j < N →
      g N j ω = Y (sample T N (j+1)) ω - Y (sample T N j) ω :=
    ae_all_iff.mpr fun N => ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => (h N j hj).2
  refine ⟨g, ⟨fun N j hj => (h N j hj).1, ⟨C + C, add_nonneg hc hc, ?_⟩, ?_⟩, he⟩
  · filter_upwards [he, hb] with ω hω h'
    intro N j hj
    rw [hω N j hj]
    exact (norm_sub_le _ _).trans (add_le_add (h' _ (grid_mem ht (Nat.succ_le_of_lt hj)))
      (h' _ (grid_mem ht hj.le)))
  · filter_upwards [he, hp] with ω hω h'
    filter_upwards [mesh_small ht h' zero_lt_one] with N hN
    intro j hj
    rw [hω N j hj, ← dist_eq_norm]
    exact (hN j hj _ (right_mem_Icc.mpr (sample_mono ht N j))).le

variable [MetricSpace E]

/-- The compensator may have unbounded speed. Only its compensated
process needs a deterministic bound on each finite time interval. -/
def LocalChart (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (X : ℝ → Ω → E)
    (F G : ℝ → Ω → ℂ) (x : E) : Prop :=
  ∃ (δ : ℝ) (f g : ℝ → Ω → ℂ), 0 < δ ∧ LocalTest P ℱ f g ∧
    (∀ T, 0 ≤ T → ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, ‖compensated f g t ω‖ ≤ C) ∧
    (∀ᵐ ω ∂P, ContinuousOn (fun s => g s ω) (Ici 0)) ∧
    (∀ᵐ ω ∂P, ContinuousOn (fun s => f s ω) (Ici 0)) ∧
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → dist (X t ω) x < δ → F t ω = f t ω ∧ G t ω = g t ω

omit [IsProbabilityMeasure P] in
theorem ChartTest.localChart {x : E} (h : ChartTest P ℱ X F G x) :
    LocalChart P ℱ X F G x := by
  obtain ⟨δ,f,g,hd,p,hb,hf,he⟩ := h
  refine ⟨δ,f,g,hd,p,?_,hb.paths,hf,he⟩
  intro T ht
  obtain ⟨C,hc,hC⟩ := hb.bounded
  exact ⟨C+C*T,by positivity,hC.mono fun _ hw _ hr => comp_bound hw hc hr⟩

theorem LocalChart.after_patch {x : E} (h : LocalChart P ℱ X F G x)
    (hs : 0 ≤ s) (ht : s ≤ T) (ha : MeasurableSet[ℱ s.toNNReal] A)
    (b : BoundedTest P F G)
    (hx : ∀ᵐ ω ∂P, ContinuousOn (fun s => X s ω) (Icc 0 T)) :
    ∃ S : Set E, IsOpen S ∧ x ∈ S ∧ Patch P ℱ T X (after s A (compensated F G)) S := by
  obtain ⟨δ,f,g,hd,p,hb,hg,hf,he⟩ := h
  have ht0 := hs.trans ht
  obtain ⟨_,K,H⟩ := hb T ht0
  obtain ⟨u,hu,hm⟩ := steps_gain (Y := after s A (compensated f g)) ht0 (add_nonneg K K)
    (fun _ _ hab ht' => after_step p hs ha hab ht' H)
    (H.mono fun _ hw => after_bound hs ht K hw)
    ((hf.and hg).mono fun _ hw =>
      after_cont hs ht ((comp_continuous hw.1 hw.2).mono Icc_subset_Ici_self))
  refine ⟨Metric.ball x (δ/2),Metric.isOpen_ball,Metric.mem_ball_self (by positivity),u,hu,?_⟩
  filter_upwards [hm,he,hx,b.paths,hg] with ω hmω heω hxω hg hg'
  filter_upwards [mesh_small ht0 hxω (half_pos hd)] with N hN
  intro j hj hstart
  have hj1 := sample_mono ht0 N j
  rw [hmω N j hj,after_diff,after_diff]
  by_cases hw : ω ∈ A
  · rw [indicator_of_mem hw,indicator_of_mem hw]
    rcases le_total (sample T N (j+1)) s with hle|hle
    · rw [max_eq_left hle,max_eq_left (hj1.trans hle),sub_self,sub_self]
    rw [max_eq_right hle]
    have D := centered_diff (le_max_of_le_left hs) (max_le hle hj1) hg hg'
      (fun r hr => heω r (hs.trans ((le_max_left _ _).trans hr.1)) (by
        have hr' : r ∈ Icc (sample T N j) (sample T N (j+1)) :=
          ⟨(le_max_right _ _).trans hr.1,hr.2⟩
        exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hN j hj r hr')
          (Metric.mem_ball.mp hstart)).trans_eq (add_halves δ))))
    simpa only [centered,sub_sub_sub_cancel_right] using D
  · simp [hw]

variable [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]

theorem local_event (b : BoundedTest P F G) (hx : Observed ℱ X)
    (good : Set E) (loc : ∀ x ∈ good, LocalChart P ℱ X F G x)
    (hp : ∀ᵐ ω ∂P, ContinuousOn (fun s => X s ω) (Ici 0) ∧ ∀ t, 0 ≤ t → X t ω ∈ good)
    (hi : ∀ r, 0 ≤ r → Integrable (compensated F G r) P)
    (hs : 0 ≤ s) (ht : s ≤ T) (ha : MeasurableSet[ℱ s.toNNReal] A) :
    (∫ x in A, compensated F G T x ∂P) = ∫ x in A, compensated F G s x ∂P := by
  obtain ⟨C,hc,hb⟩ := b.bounded
  have H := hp.mono fun ω h => h.1.mono (show Icc 0 T ⊆ Ici 0 from Icc_subset_Ici_self)
  have ht0 := hs.trans ht
  have K : 0 ≤ C + C*T := by positivity
  have hy : ∀ᵐ ω ∂P, after s A (compensated F G) 0 ω = 0 ∧
      ∀ t ∈ Icc 0 T, ‖after s A (compensated F G) t ω‖ ≤ (C+C*T)+(C+C*T) := by
    filter_upwards [hb] with ω h
    exact ⟨by simp [after,max_eq_left hs],after_bound hs ht K fun _ h' => comp_bound h hc h'⟩
  have he := (local_mean ht0 hx good (fun x h => (loc x h).after_patch hs ht ha b H)
    (hp.mono fun ω h => ⟨h.1.mono Icc_subset_Ici_self,fun t ht => h.2 t ht.1⟩)
    (add_nonneg K K) hy).2
  unfold after at he
  rw [max_eq_right ht,integral_indicator (ℱ.le _ _ ha),integral_sub (hi T ht0).restrict (hi s hs).restrict,
    sub_eq_zero] at he
  exact he

theorem chart_event (b : BoundedTest P F G) (hx : Observed ℱ X)
    (good : Set E) (loc : ∀ x ∈ good, ChartTest P ℱ X F G x)
    (hp : ∀ᵐ ω ∂P, ContinuousOn (fun s => X s ω) (Ici 0) ∧ ∀ t, 0 ≤ t → X t ω ∈ good)
    (hs : 0 ≤ s) (ht : s ≤ T) (ha : MeasurableSet[ℱ s.toNNReal] A) :
    (∫ x in A, compensated F G T x ∂P) = ∫ x in A, compensated F G s x ∂P := by
  exact local_event b hx good (fun x h => (loc x h).localChart) hp
    (fun r hr => (chart_mean b hx good loc hp ⟨r,hr⟩).1) hs ht ha

end FlagAreas.Patching
