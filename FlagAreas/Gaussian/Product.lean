module

public import FlagAreas.Gaussian.Multiplier

/-! A martingale product rule for weights of bounded variation. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t T C : ℝ} {F G M D R : ℝ → Ω → ℂ}
    {A : Set Ω}

def product (M D R : ℝ → Ω → ℂ) :=
  version (fun u x => D u x * M u x) (fun u x => R u x * M u x)

omit m in
theorem integral_eq {x : Ω} (_h : ContinuousOn (fun u => G u x) (Ici 0)) (ht : 0 ≤ t) :
    accumulated G t x = ∫ u in (0:ℝ)..t, G u x := by
  apply intervalIntegral.integral_congr
  intro u hu
  dsimp only
  rw [max_eq_left (show 0 ≤ u from cut le_rfl ht hu)]

theorem product_eq (w : Weight P ℱ D R) (h : Regular P ℱ M) :
    ∀ᵐ x ∂P, ∀ t, 0 ≤ t → product M D R t x =
      D t x * M t x - ∫ u in (0:ℝ)..t, R u x * M u x := by
  filter_upwards [w.paths,h.paths] with x hw hm t ht
  have H : ContinuousOn (fun u => R u x * M u x) (Ici 0) := hw.2.1.mul hm
  rw [product,version_eq H ht,compensated,integral_eq H ht]

theorem product_diff (w : Weight P ℱ D R) (h : Regular P ℱ M) (hs : 0 ≤ s) (ht : s ≤ t) :
    ∀ᵐ x ∂P, product M D R t x - product M D R s x =
      D s x * (M t x - M s x) + ∫ u in s..t, R u x * (M t x - M u x) := by
  filter_upwards [w.paths,h.paths,product_eq w h] with x hw hm he
  have H : ContinuousOn (fun u => R u x * M u x) (Ici 0) := hw.2.1.mul hm
  have H' : ContinuousOn (fun u => R u x * M t x) (Ici 0) := hw.2.1.mul continuousOn_const
  have hi := (H.mono (cut hs ht)).intervalIntegrable (μ := volume)
  have he' : (∫ u in s..t, R u x) = D t x - D s x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (hw.1.mono fun _ hu => hs.trans hu.1) (fun u hu => hw.2.2.1 u (hs.trans_lt hu.1))
      (hw.2.1.mono (cut hs ht)).intervalIntegrable
  rw [he t (hs.trans ht),he s hs,← intervalIntegral.integral_add_adjacent_intervals
    (H.mono (cut le_rfl hs)).intervalIntegrable hi]
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub (H'.mono (cut hs ht)).intervalIntegrable hi,
    intervalIntegral.integral_mul_const,he']
  ring


theorem product_bound (w : Weight P ℱ D R) (h : Regular P ℱ M) (ht : 0 ≤ T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x ∂P, ∀ t ∈ Icc 0 T, ‖product M D R t x‖ ≤ B := by
  obtain ⟨C,hC,hb⟩ := h.bounded T ht
  refine ⟨C+C,add_nonneg hC hC,?_⟩
  filter_upwards [hb,w.paths,h.paths,product_eq w h] with x hx hw hm he t ht'
  rw [he t ht'.1]
  apply (norm_sub_le _ _).trans
  refine add_le_add ?_ ((intervalIntegral.norm_integral_le_integral_norm ht'.1).trans
    (variation_bound le_rfl ht'.1 hw.2.1 hm (hw.2.2.2.2 _ _ le_rfl ht'.1) hC
      (fun u hu => hx _ ⟨hu.1,hu.2.trans ht'.2⟩)))
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw.2.2.2.1 _ ht'.1)).trans (hx _ ht')

variable [IsProbabilityMeasure P]

theorem Regular.weighted (h : Regular P ℱ M) (w : Weight P ℱ D R) :
    Regular P ℱ (product M D R) := by
  have hm (t : ℝ≥0) : StronglyMeasurable[ℱ t] (product M D R t) :=
    version_meas (fun u hu => (w.obs _ hu).mul (h.obs _ hu))
      (fun u hu => (w.speed _ hu).mul (h.obs _ hu)) t
  have hi (t : ℝ≥0) : Integrable (product M D R t) P := by
    obtain ⟨B,_,hb⟩ := product_bound w h t.val_nonneg
    exact (integrable_const B).mono' ((hm t).mono (ℱ.le _)).aestronglyMeasurable
      (hb.mono fun _ hx => hx _ ⟨t.val_nonneg,le_rfl⟩)
  refine ⟨⟨hm,hi,?_⟩,?_,fun T ht => product_bound w h ht⟩
  · intro s t hst A ha
    have H : MeasurableSet[ℱ (s:ℝ).toNNReal] A := by rwa [Real.toNNReal_coe]
    obtain ⟨hir,hzr⟩ := remainder h w s.val_nonneg (t := t) hst H
    have hid := ((hi t).sub (hi s)).congr (product_diff w h s.val_nonneg (t := t) hst)
    have hl : Integrable (fun x => D s x * (M t x - M s x)) P :=
      (hid.sub hir).congr (ae_of_all _ fun _ => add_sub_cancel_right _ _)
    symm
    erw [← sub_eq_zero,← integral_sub (hi t).restrict (hi s).restrict,
      integral_congr_ae (ae_restrict_of_ae (product_diff w h s.val_nonneg (t := t) hst)),
      integral_add hl.restrict hir.restrict,hzr,add_zero]
    exact h.cancel s.val_nonneg hst (w.obs _ s.val_nonneg) hl H
  · filter_upwards [w.paths,h.paths] with x hw hx
    have H : ContinuousOn (fun u => R u x * M u x) (Ici 0) := hw.2.1.mul hx
    exact (comp_continuous (F := fun u y => D u y * M u y)
      (G := fun u y => R u y * M u y) (ω := x) (hw.1.mul hx) H).congr fun t ht =>
        version_eq H ht

end FlagAreas.Gaussian
