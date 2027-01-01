module

public import FlagAreas.Patching.Cover

/-! Transfer from localized tests to bounded martingale increments. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Patching

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t T C : ℝ} {F G : ℝ → Ω → ℂ}

theorem eventual_version {u : ℕ → Ω → ℂ} (hm : ∀ i, Measurable (u i)) :
    ∃ v : Ω → ℂ, Measurable v ∧ ∀ ω y, (∀ᶠ i in atTop, u i ω = y) → v ω = y := by
  let R (ω : Ω) := limsup (fun i => (u i ω).re) atTop
  let I (ω : Ω) := limsup (fun i => (u i ω).im) atTop
  have hr : Measurable R := Measurable.limsup (fun i => Complex.measurable_re.comp (hm i))
  have hi : Measurable I := Measurable.limsup (fun i => Complex.measurable_im.comp (hm i))
  refine ⟨fun ω => ↑(R ω) + ↑(I ω) * Complex.I, by fun_prop, fun ω y h => ?_⟩
  have H : Tendsto (fun i => u i ω) atTop (𝓝 y) :=
    tendsto_const_nhds.congr' (h.mono fun _ h' => h'.symm)
  have he : R ω = y.re := (Complex.continuous_re.continuousAt.tendsto.comp H).limsup_eq
  have he' : I ω = y.im := (Complex.continuous_im.continuousAt.tendsto.comp H).limsup_eq
  simp only [he, he', Complex.re_add_im]

variable [IsProbabilityMeasure P]

theorem Step.limit {u : ℕ → Ω → ℂ} {Y : Ω → ℂ} (h : ∀ k, Step P ℱ s t (u k))
    (hb : ∀ᵐ ω ∂P, ∀ k, ‖u k ω‖ ≤ C) (hy : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, u k ω = Y ω) :
    ∃ v, Step P ℱ s t v ∧ v =ᵐ[P] Y := by
  obtain ⟨v, hm, he⟩ := eventual_version (m := ℱ t.toNNReal) (fun i => (h i).meas)
  have hv : v =ᵐ[P] Y := hy.mono fun ω hω => he ω _ hω
  have lim : ∀ᵐ ω ∂P, Tendsto (fun k => u k ω) atTop (𝓝 (v ω)) := by
    filter_upwards [hy, hv] with ω hω hω'
    exact tendsto_const_nhds.congr' (hω.mono fun _ hk => hω'.trans hk.symm)
  refine ⟨v, ⟨hm, (integrable_const C).mono' (hm.mono (ℱ.le _) le_rfl).aestronglyMeasurable
    ?_, ?_⟩, hv⟩
  · filter_upwards [hb, lim] with ω hω h'
    exact le_of_tendsto h'.norm (Eventually.of_forall hω)
  · intro e he'
    have H := tendsto_integral_of_dominated_convergence (μ := P.restrict e) (fun _ => C)
      (fun i => (h i).int.restrict.aestronglyMeasurable) (integrable_const _)
      (fun k => ae_restrict_of_ae (hb.mono fun ω hω => hω k)) (ae_restrict_of_ae lim)
    exact tendsto_nhds_unique H (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => ((h i).mean e he').symm))

theorem local_step (p : LocalTest P ℱ F G) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hb : ∀ᵐ ω ∂P, ∀ r ∈ Icc 0 T, ‖compensated F G r ω‖ ≤ C) :
    ∃ v, Step P ℱ s t v ∧
      v =ᵐ[P] fun ω => compensated F G t ω - compensated F G s ω := by
  obtain ⟨τ, hτ, M, hm, he⟩ := p
  have hst' := Real.toNNReal_mono hst
  refine Step.limit (u := fun k ω => M k t.toNNReal ω - M k s.toNNReal ω)
    (C := C + C) ?_ ?_ ?_
  · intro k
    have H := (hm k).stronglyMeasurable t.toNNReal
    have H' := ((hm k).stronglyMeasurable s.toNNReal).mono (ℱ.mono hst')
    refine ⟨?_, ((hm k).integrable _).sub ((hm k).integrable _), ?_⟩
    · let _ := ℱ t.toNNReal
      exact H.measurable.sub H'.measurable
    · intro e he'
      rw [integral_sub ((hm k).integrable _).restrict ((hm k).integrable _).restrict,
        (hm k).setIntegral_eq hst' he', sub_self]
  · filter_upwards [hb, he] with ω hω heω
    intro k
    rw [heω, heω]
    have H (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ T) :
        (↑(min r.toNNReal (τ k ω)) : ℝ) ∈ Icc 0 T :=
      ⟨NNReal.coe_nonneg _, (NNReal.coe_le_coe.mpr (min_le_left _ _)).trans
        ((Real.coe_toNNReal _ hr).le.trans hr')⟩
    exact (norm_sub_le _ _).trans (add_le_add (hω _ (H t (hs.trans hst) ht))
      (hω _ (H s hs (hst.trans ht))))
  · filter_upwards [hτ, he] with ω hω heω
    filter_upwards [hω.eventually (eventually_ge_atTop t.toNNReal)] with k hk
    rw [heω, heω, min_eq_left hk, min_eq_left (hst'.trans hk), Real.coe_toNNReal _ hs,
      Real.coe_toNNReal _ (hs.trans hst)]


omit [IsProbabilityMeasure P] in
theorem mesh_small {E : Type*} [PseudoMetricSpace E] {x : ℝ → E} (ht : 0 ≤ T)
    (hx : ContinuousOn x (Icc 0 T)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N in atTop, ∀ j, j < N → ∀ u ∈ Icc (sample T N j) (sample T N (j+1)),
      dist (x u) (x (sample T N j)) < δ := by
  obtain ⟨ε, hε, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hx) δ hd
  have H : Tendsto (fun N : ℕ => T / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [H.eventually (gt_mem_nhds hε)] with N hN
  intro j hj u h
  have h1 : sample T N j ∈ Icc 0 T := grid_mem ht hj.le
  have h2 : sample T N (j+1) ∈ Icc 0 T := grid_mem ht (Nat.succ_le_of_lt hj)
  apply hu _ ⟨h1.1.trans h.1, h.2.trans h2.2⟩ _ h1
  apply lt_of_le_of_lt _ (show T / N < ε from hN)
  rw [← grid_dist ht N j, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h.1)]
  exact (sub_le_sub h.2 le_rfl).trans (le_abs_self _)

theorem local_gain (p : LocalTest P ℱ F G) (ht : 0 ≤ T) (hc : 0 ≤ C)
    (hb : ∀ᵐ ω ∂P, ∀ r ∈ Icc 0 T, ‖compensated F G r ω‖ ≤ C)
    (hp : ∀ᵐ ω ∂P, ContinuousOn (fun s => compensated F G s ω) (Icc 0 T)) :
    ∃ g : Gain Ω, Fair P ℱ T g ∧ ∀ᵐ ω ∂P, ∀ N j, j < N →
      g N j ω = compensated F G (sample T N (j+1)) ω - compensated F G (sample T N j) ω := by
  have H (N j : ℕ) : ∃ v, j < N → Step P ℱ (sample T N j) (sample T N (j+1)) v ∧
      v =ᵐ[P] fun ω => compensated F G (sample T N (j+1)) ω - compensated F G (sample T N j) ω := by
    by_cases hj : j < N
    · obtain ⟨v, h⟩ := local_step p (s := sample T N j) (t := sample T N (j+1))
        (grid_mem ht hj.le).1 (sample_mono ht N j) (grid_mem ht (Nat.succ_le_of_lt hj)).2 hb
      exact ⟨v, fun _ => h⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose g h using H
  have he : ∀ᵐ ω ∂P, ∀ N j, j < N →
      g N j ω = compensated F G (sample T N (j+1)) ω - compensated F G (sample T N j) ω :=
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

end FlagAreas.Patching
