module

public import FlagAreas.Patching.Increments
public import FlagAreas.Geometry.SmoothMatrix

/-! The forward equation tested on an event known at the starting time. -/

open Filter MeasureTheory Topology Set
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Uniqueness

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {F G : ℝ → Ω → ℂ}
    {s t : ℝ} {A : Set Ω}

theorem event_mean (loc : LocalTest P ℱ F G) (b : BoundedTest P F G)
    (hs : 0 ≤ s) (hA : MeasurableSet[ℱ s.toNNReal] A) (ht : s ≤ t) :
    (∫ x in A, compensated F G t x ∂P) = ∫ x in A, compensated F G s x ∂P := by
  obtain ⟨C,hC,hb⟩ := b.bounded
  have H : ∀ᵐ ω ∂P, ∀ r ∈ Icc 0 t, ‖compensated F G r ω‖ ≤ C + C * t := by
    filter_upwards [hb] with ω h
    intro r hr
    apply (norm_sub_le _ _).trans
    refine add_le_add (h r hr.1).1 ?_
    have he : ‖accumulated G r ω‖ ≤ C * |r - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun u _ => (h (max u 0) (le_max_right _ _)).2)
    rw [sub_zero, abs_of_nonneg hr.1] at he
    exact he.trans (mul_le_mul_of_nonneg_left hr.2 hC)
  obtain ⟨v,hv,he⟩ := Patching.local_step loc hs ht le_rfl H
  have eq := hv.mean A hA
  have hi (r : ℝ) (hr : 0 ≤ r) : IntegrableOn (compensated F G r) A P :=
    (loc.mean b ⟨r,hr⟩).1.integrableOn
  rw [integral_congr_ae (ae_restrict_of_ae he),
    integral_sub (hi t (hs.trans ht)) (hi s hs), sub_eq_zero] at eq
  exact eq

theorem event_deriv (loc : LocalTest P ℱ F G) (b : BoundedTest P F G)
    (hs : 0 ≤ s) (hA : MeasurableSet[ℱ s.toNNReal] A) (ht : s < t) :
    HasDerivAt (fun r => ∫ x in A, F r x ∂P) (∫ x in A, G t x ∂P) t := by
  obtain ⟨C,_,hb⟩ := b.bounded
  have hf (r : ℝ) (hr : 0 ≤ r) : Integrable (F r) P :=
    (integrable_const C).mono' (b.obs r hr) (hb.mono fun ω h => (h r hr).1)
  have hi (r : ℝ) (hr : 0 ≤ r) : Integrable (accumulated G r) P :=
    ((hf r hr).sub (loc.mean b ⟨r,hr⟩).1).congr (ae_of_all _ fun ω => by exact sub_sub_cancel _ _)
  have ht' := hs.trans ht.le
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := P.restrict A) (F := accumulated G) (F' := fun u => G (max u 0))
    (s := Ici 0) (x₀ := t) (bound := fun _ => C) (Ici_mem_nhds (hs.trans_lt ht))
    ((eventually_ge_nhds (hs.trans_lt ht)).mono fun u hu =>
      (hi u hu).restrict.aestronglyMeasurable) (hi t ht').restrict
    (b.drift _ (le_max_right _ _)).restrict
    (ae_restrict_of_ae (hb.mono fun ω h u _ => (h _ (le_max_right u 0)).2)) (integrable_const _)
    (by
      filter_upwards [ae_restrict_of_ae b.paths] with ω h
      intro u _
      have hc : Continuous (fun r : ℝ => G (max r 0) ω) :=
        h.comp_continuous (by fun_prop) (fun _ => le_max_right _ _)
      exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt)
  have hd := H.2
  rw [max_eq_left ht'] at hd
  refine (hd.add_const (∫ x in A, compensated F G s x ∂P)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ge_nhds ht] with r hr
  have he := event_mean loc b hs hA hr
  unfold compensated at he
  rw [integral_sub (hf r (hs.trans hr)).restrict (hi r (hs.trans hr)).restrict] at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

end FlagAreas.Uniqueness
