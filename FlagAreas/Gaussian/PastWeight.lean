module

public import FlagAreas.Gaussian.Law

/-! Testing the moment equations against a random variable known at an earlier time. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t T C : ℝ} {F G M D R : ℝ → Ω → ℂ}
    {A : Set Ω}

variable {f : Ω → ℂ} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem past_integrable (hf : Measurable[ℱ s.toNNReal] f)
    (hb : ∀ᵐ ω ∂P, ‖f ω‖ ≤ 1) {g : Ω → ℂ} (hi : Integrable g P) :
    Integrable (fun ω => f ω * g ω) P := by
  apply hi.norm.mono' (((hf.mono (ℱ.le _) le_rfl).aestronglyMeasurable).mul hi.aestronglyMeasurable)
  filter_upwards [hb] with ω h
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) h

theorem past_deriv (loc : LocalTest P ℱ F G) (b : BoundedTest P F G)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun u => F u ω) (Ici 0))
    (hs : 0 ≤ s) (hA : MeasurableSet[ℱ s.toNNReal] A) (ht : s < t)
    (hf : Measurable[ℱ s.toNNReal] f) (hb : ∀ᵐ ω ∂P, ‖f ω‖ ≤ 1) :
    HasDerivAt (fun r => ∫ x in A, f x * F r x ∂P) (∫ x in A, f x * G t x ∂P) t := by
  obtain ⟨M,hm,he⟩ := regular_of_local loc b hc
  obtain ⟨C,_,hC⟩ := b.bounded
  have hi (r : ℝ) (hr : 0 ≤ r) : Integrable (fun x => f x * F r x) P :=
    past_integrable hf hb ((integrable_const C).mono' (b.obs r hr) (hC.mono fun _ h => (h r hr).1))
  have hj (r : ℝ) (hr : 0 ≤ r) : Integrable (fun x => f x * M r x) P :=
    past_integrable hf hb (hm.fair.int ⟨r,hr⟩)
  have hk (r : ℝ) (hr : 0 ≤ r) : Integrable (fun x => f x * accumulated G r x) P := by
    refine ((hi r hr).sub (hj r hr)).congr ?_
    filter_upwards [he] with x hx
    simp [hx r hr,compensated,mul_sub]
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := P.restrict A) (F := fun u x => f x * accumulated G u x)
    (F' := fun u x => f x * G (max u 0) x) (s := Ici 0) (x₀ := t)
    (bound := fun _ => C) (Ici_mem_nhds (hs.trans_lt ht))
    ((eventually_ge_nhds (hs.trans_lt ht)).mono fun u hu =>
      (hk u hu).restrict.aestronglyMeasurable) (hk t (hs.trans ht.le)).restrict
    (((hf.mono (ℱ.le _) le_rfl).aestronglyMeasurable.mul (b.drift _ (le_max_right _ _))).restrict)
    (by
      filter_upwards [ae_restrict_of_ae hC,ae_restrict_of_ae hb] with x h h' u _
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) h').trans (h _ (le_max_right u 0)).2)
    (integrable_const _) (by
      filter_upwards [ae_restrict_of_ae b.paths] with x h u hu
      rw [max_eq_left (show 0 ≤ u from hu)]
      exact (accumulated_deriv h hu).const_mul _)
  have hd := H.2
  rw [max_eq_left (hs.trans ht.le)] at hd
  refine (hd.add_const (∫ x in A, f x * M s x ∂P)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ge_nhds ht] with r hr
  have hr' := hs.trans hr
  have hz := hm.cancel hs hr hf (past_integrable hf hb
    ((hm.fair.int ⟨r,hr'⟩).sub (hm.fair.int ⟨s,hs⟩))) hA
  simp only [mul_sub] at hz
  rw [integral_sub (hj r hr').restrict (hj s hs).restrict,sub_eq_zero] at hz
  rw [← hz,← integral_add (hk r hr').restrict (hj r hr').restrict]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae he] with x hx
  simp [hx r hr',compensated,mul_sub]

end FlagAreas.Gaussian
