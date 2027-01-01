module

public import FlagAreas.Gaussian.Product
public import FlagAreas.Uniqueness.Event

/-! Continuous martingale versions of bounded local tests. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t T C : ℝ} {F G M D R : ℝ → Ω → ℂ}
    {A : Set Ω}

variable [IsProbabilityMeasure P]

theorem regular_of_local (p : LocalTest P ℱ F G) (b : BoundedTest P F G)
    (hc : ∀ᵐ x ∂P, ContinuousOn (fun u => F u x) (Ici 0)) :
    ∃ M, Regular P ℱ M ∧ ∀ᵐ x ∂P, ∀ t, 0 ≤ t → M t x = compensated F G t x := by
  obtain ⟨τ,hτ,Y,hy,he⟩ := p
  choose v hv hv' using fun t : ℝ≥0 => eventual_version (m := ℱ t)
    (u := fun k => Y k t) (fun k => ((hy k).stronglyMeasurable t).measurable)
  let Z (t : ℝ) := v t.toNNReal
  have H : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → Z t x = compensated F G t x := by
    filter_upwards [hτ,he] with x hx h t ht
    apply hv'
    filter_upwards [hx.eventually (eventually_ge_atTop t.toNNReal)] with k hk
    rw [h,min_eq_left hk,Real.coe_toNNReal _ ht]
  have hZ (t : ℝ≥0) : Z t =ᵐ[P] compensated F G t := H.mono fun _ hx => hx _ t.val_nonneg
  have loc : LocalTest P ℱ F G := ⟨τ,hτ,Y,hy,he⟩
  refine ⟨Z,⟨⟨?_,fun t => (loc.mean b t).1.congr (hZ t).symm,?_⟩,?_,?_⟩,H⟩
  · intro t
    unfold Z
    rw [Real.toNNReal_coe]
    exact (hv t).stronglyMeasurable
  · intro s t hst A ha
    rw [integral_congr_ae (ae_restrict_of_ae (hZ s)),integral_congr_ae (ae_restrict_of_ae (hZ t))]
    exact (Uniqueness.event_mean loc b s.val_nonneg (t := t) (s := ↑s) (A := A)
      (by rw [Real.toNNReal_coe]; exact ha) hst).symm
  · filter_upwards [hc,b.paths,H] with x hf hg hx
    exact (comp_continuous hf hg).congr hx
  · intro T ht
    obtain ⟨C,hC,hb⟩ := b.bounded
    refine ⟨C+C*T,by positivity,?_⟩
    filter_upwards [H,hb] with x hx hb' t h
    rw [hx t h.1]
    exact comp_bound hb' hC h

theorem Regular.local_test (h : Regular P ℱ M)
    (he : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → M t x = compensated F G t x) :
    LocalTest P ℱ F G := by
  refine ⟨fun k _ => k,ae_of_all _ fun _ => tendsto_natCast_atTop_atTop,
    fun k t => M (min (t:ℝ) (k:ℝ)),fun k => ?_,?_⟩
  · simpa only [NNReal.coe_natCast] using! (h.fair.stop k).martingale
  · filter_upwards [he] with x hx k t
    rw [NNReal.coe_min,NNReal.coe_natCast]
    exact hx _ (le_min t.val_nonneg (by positivity))

end FlagAreas.Gaussian
