module

public import FlagAreas.Patching.Increments

/-! Local-to-global expectation identities for tests defined in charts. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Patching

variable {Ω E : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t T C : ℝ} {F G F' G' : ℝ → Ω → ℂ}
    {X : ℝ → Ω → E}

def centered (F G : ℝ → Ω → ℂ) (t : ℝ) (ω : Ω) : ℂ :=
  compensated F G t ω - F 0 ω

omit m in
theorem comp_bound {ω : Ω} (h : ∀ s, 0 ≤ s → ‖F s ω‖ ≤ C ∧ ‖G s ω‖ ≤ C)
    (hc : 0 ≤ C) (ht : t ∈ Icc 0 T) : ‖compensated F G t ω‖ ≤ C + C * T := by
  apply (norm_sub_le _ _).trans
  refine add_le_add (h t ht.1).1 ?_
  have H : ‖accumulated G t ω‖ ≤ C * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (fun r _ => (h (max r 0) (le_max_right _ _)).2)
  rw [sub_zero, abs_of_nonneg ht.1] at H
  exact H.trans (mul_le_mul_of_nonneg_left ht.2 hc)

omit m in
theorem comp_continuous {ω : Ω} (hf : ContinuousOn (fun s => F s ω) (Ici 0))
    (hg : ContinuousOn (fun s => G s ω) (Ici 0)) :
    ContinuousOn (fun t => compensated F G t ω) (Ici 0) := by
  have hc : Continuous (fun r : ℝ => G (max r 0) ω) :=
    hg.comp_continuous (by fun_prop) (fun _ => le_max_right _ _)
  have H : Continuous (fun t => accumulated G t ω) :=
    continuous_iff_continuousAt.mpr fun t =>
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt
  exact hf.sub H.continuousOn

omit m in
private theorem accumulated_sub {ω : Ω} (hg : ContinuousOn (fun s => G s ω) (Ici 0)) :
    accumulated G t ω - accumulated G s ω = ∫ r in s..t, G (max r 0) ω := by
  have hc : Continuous (fun r : ℝ => G (max r 0) ω) :=
    hg.comp_continuous (by fun_prop) (fun _ => le_max_right _ _)
  exact sub_eq_iff_eq_add'.mpr
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm

omit m in
theorem centered_diff {ω : Ω} (hs : 0 ≤ s) (hst : s ≤ t)
    (hg : ContinuousOn (fun r => G r ω) (Ici 0))
    (hg' : ContinuousOn (fun r => G' r ω) (Ici 0))
    (he : ∀ r ∈ Icc s t, F r ω = F' r ω ∧ G r ω = G' r ω) :
    compensated F' G' t ω - compensated F' G' s ω =
      centered F G t ω - centered F G s ω := by
  have ha : accumulated G t ω - accumulated G s ω =
      accumulated G' t ω - accumulated G' s ω := by
    rw [accumulated_sub hg, accumulated_sub hg']
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hst]
    intro r hr
    simp only [max_eq_left (hs.trans hr.1)]
    exact (he r hr).2
  rw [centered, centered, sub_sub_sub_cancel_right, compensated, compensated, compensated,
    compensated, (he t (right_mem_Icc.mpr hst)).1, (he s (left_mem_Icc.mpr hst)).1]
  rw [sub_sub_sub_comm, sub_sub_sub_comm (F' t ω) (accumulated G t ω), ha]

variable [MetricSpace E]

/-- Around a given state a global test agrees with both the observable
and its drift. This condition is only imposed on the process paths. -/
def ChartTest (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (X : ℝ → Ω → E)
    (F G : ℝ → Ω → ℂ) (x : E) : Prop :=
  ∃ (δ : ℝ) (f g : ℝ → Ω → ℂ), 0 < δ ∧ LocalTest P ℱ f g ∧
    BoundedTest P f g ∧ (∀ᵐ ω ∂P, ContinuousOn (fun s => f s ω) (Ici 0)) ∧
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → dist (X t ω) x < δ → F t ω = f t ω ∧ G t ω = g t ω

variable [IsProbabilityMeasure P]

theorem ChartTest.patch {x : E} (h : ChartTest P ℱ X F G x)
    (ht : 0 ≤ T) (b : BoundedTest P F G)
    (hx : ∀ᵐ ω ∂P, ContinuousOn (fun s => X s ω) (Icc 0 T)) :
    ∃ S : Set E, IsOpen S ∧ x ∈ S ∧ Patch P ℱ T X (centered F G) S := by
  obtain ⟨δ, f, g, hd, p, hb, hf, he⟩ := h
  obtain ⟨C, hc, hC⟩ := hb.bounded
  obtain ⟨u, hu, hm⟩ := local_gain p ht (show 0 ≤ C + C * T by positivity)
    (hC.mono fun ω hω _ hr => comp_bound hω hc hr)
    ((hf.and hb.paths).mono fun ω hω => (comp_continuous hω.1 hω.2).mono Icc_subset_Ici_self)
  refine ⟨Metric.ball x (δ / 2), Metric.isOpen_ball, Metric.mem_ball_self (by positivity), u, hu, ?_⟩
  filter_upwards [hm, he, hx, b.paths, hb.paths] with ω hmω heω hxω hg hg'
  filter_upwards [mesh_small ht hxω (half_pos hd)] with N hN
  intro j hj hstart
  have hj0 : 0 ≤ sample T N j := (grid_mem ht hj.le).1
  rw [hmω N j hj]
  refine centered_diff hj0 (sample_mono ht N j) hg hg' fun r hr =>
    heω r (hj0.trans hr.1) ?_
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hN j hj r hr)
    (Metric.mem_ball.mp hstart)).trans_eq (add_halves δ))


variable [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]

theorem chart_mean (b : BoundedTest P F G) (hx : Observed ℱ X)
    (good : Set E) (loc : ∀ x ∈ good, ChartTest P ℱ X F G x)
    (hp : ∀ᵐ ω ∂P, ContinuousOn (fun s => X s ω) (Ici 0) ∧ ∀ t, 0 ≤ t → X t ω ∈ good)
    (T : ℝ≥0) : Integrable (compensated F G T) P ∧
      (∫ ω, compensated F G T ω ∂P) = ∫ ω, F 0 ω ∂P := by
  obtain ⟨C, hc, hb⟩ := b.bounded
  have H := hp.mono fun ω h => h.1.mono (show Icc 0 (T : ℝ) ⊆ Ici 0 from Icc_subset_Ici_self)
  have hy : ∀ᵐ ω ∂P, centered F G 0 ω = 0 ∧
      ∀ t ∈ Icc 0 (T : ℝ), ‖centered F G t ω‖ ≤ C + C * T + C := by
    filter_upwards [hb] with ω h
    exact ⟨by simp [centered, compensated, accumulated], fun t ht =>
      (norm_sub_le _ _).trans (add_le_add (comp_bound h hc ht) (h 0 le_rfl).1)⟩
  obtain ⟨hi, he⟩ := local_mean T.2 hx good (fun x h => (loc x h).patch T.2 b H)
    (hp.mono fun ω h => ⟨h.1.mono Icc_subset_Ici_self, fun t ht => h.2 t ht.1⟩)
    (show 0 ≤ C + C * T + C by positivity) hy
  have h0 : Integrable (F 0) P := (integrable_const C).mono' (b.obs 0 le_rfl)
    (hb.mono fun ω h => (h 0 le_rfl).1)
  have heq : compensated F G T = fun ω => centered F G T ω + F 0 ω := by
    funext ω; simp [centered]
  rw [heq]
  exact ⟨hi.add h0, (integral_add hi h0).trans (by rw [he, zero_add])⟩

theorem chart_dynkin (b : BoundedTest P F G) (hx : Observed ℱ X)
    (good : Set E) (loc : ∀ x ∈ good, ChartTest P ℱ X F G x)
    (hp : ∀ᵐ ω ∂P, ContinuousOn (fun s => X s ω) (Ici 0) ∧ ∀ t, 0 ≤ t → X t ω ∈ good)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r => ∫ ω, F r ω ∂P) (∫ ω, G t ω ∂P) (Ici 0) t :=
  b.dynkin_of_mean (chart_mean b hx good loc hp) t ht

end FlagAreas.Patching
