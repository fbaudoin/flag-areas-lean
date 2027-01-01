module

public import FlagAreas.Patching.Version

/-! Conditional cancellation under an adapted finite-variation multiplier. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t T C : ℝ} {F G M D R : ℝ → Ω → ℂ}
    {A : Set Ω}

structure Weight (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (D R : ℝ → Ω → ℂ) : Prop where
  obs : Observed ℱ D
  speed : Observed ℱ R
  paths : ∀ᵐ ω ∂P, ContinuousOn (fun u => D u ω) (Ici 0) ∧
    ContinuousOn (fun u => R u ω) (Ici 0) ∧
    (∀ u, 0 < u → HasDerivAt (fun v => D v ω) (R u ω) u) ∧
    (∀ u, 0 ≤ u → ‖D u ω‖ ≤ 1) ∧
    ∀ a b, 0 ≤ a → a ≤ b → (∫ u in a..b, ‖R u ω‖) ≤ 1

structure Regular (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (M : ℝ → Ω → ℂ) : Prop where
  fair : Construction.Fair P ℱ M
  paths : ∀ᵐ ω ∂P, ContinuousOn (fun u => M u ω) (Ici 0)
  bounded : ∀ T, 0 ≤ T → ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂P, ∀ u ∈ Icc 0 T, ‖M u ω‖ ≤ C

theorem Regular.obs (h : Regular P ℱ M) : Observed ℱ M := by
  intro u hu
  have H := h.fair.meas u.toNNReal
  rw [Real.coe_toNNReal _ hu] at H
  exact H.measurable

variable [IsProbabilityMeasure P]

theorem Regular.cancel (h : Regular P ℱ M) (hs : 0 ≤ s) (ht : s ≤ t)
    {f : Ω → ℂ} (hf : Measurable[ℱ s.toNNReal] f)
    (hi : Integrable (fun ω => f ω * (M t ω - M s ω)) P)
    (ha : MeasurableSet[ℱ s.toNNReal] A) :
    ∫ ω in A, f ω * (M t ω - M s ω) ∂P = 0 := by
  let g (ω : Ω) := M t ω - M s ω
  have hg : Integrable g P := (h.fair.int ⟨t, hs.trans ht⟩).sub (h.fair.int ⟨s,hs⟩)
  have he : (fun _ => (0 : ℂ)) =ᵐ[P] P[g | ℱ s.toNNReal] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le _) hg
      (fun _ _ _ => (integrable_const _).integrableOn) ?_ stronglyMeasurable_const.aestronglyMeasurable
    intro B hB _
    have H := h.fair.eq ⟨s,hs⟩ ⟨t,hs.trans ht⟩ ht B (by
      rwa [Real.toNNReal_of_nonneg hs] at hB)
    unfold g
    have i : Integrable (M t) P := h.fair.int ⟨t, hs.trans ht⟩
    have j : Integrable (M s) P := h.fair.int ⟨s,hs⟩
    change (∫ x in B, M s x ∂P) = ∫ x in B, M t x ∂P at H
    rw [integral_sub i.restrict j.restrict]
    rw [H, sub_self,integral_zero]
  have H := condExp_bilin_of_stronglyMeasurable_left
    (ContinuousLinearMap.mul ℝ ℂ) hf.stronglyMeasurable (g := g) hi hg
  rw [← setIntegral_condExp (ℱ.le _) hi ha]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae H,ae_restrict_of_ae he] with ω hω hω'
  exact hω.trans (show f ω * P[g | ℱ s.toNNReal] ω = 0 from by rw [← hω',mul_zero])


theorem average_zero (hs : 0 ≤ s) (ht : s ≤ t)
    (hm : ∀ u, 0 ≤ u → Measurable (F u))
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun u => F u ω) (Ici 0))
    (hb : ∀ᵐ ω ∂P, (∫ u in s..t, ‖F u ω‖) ≤ C)
    (hz : ∀ u ∈ Icc s t, Integrable (F u) P → (∫ ω in A, F u ω ∂P) = 0) :
    Integrable (fun ω => ∫ u in s..t, F u ω) P ∧
      (∫ ω in A, (∫ u in s..t, F u ω) ∂P) = 0 := by
  let μ := volume.restrict (Ioc s t)
  let Y := observedDrift F t
  have H : Measurable Y := drift_meas (hs.trans ht) (fun u hu => hm u hu.1)
  have he : ∀ᵐ ω ∂P, (fun u => Y (u,ω)) =ᵐ[μ] fun u => F u ω := by
    filter_upwards [hc] with ω h
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact drift_eq h ⟨hs.trans hu.1.le,hu.2⟩
  have hi : Integrable Y (μ.prod P) := by
    refine (integrable_prod_iff' H.aestronglyMeasurable).mpr ⟨?_,
      (integrable_const C).mono' (H.norm.stronglyMeasurable.integral_prod_left'
        (μ := μ)).aestronglyMeasurable ?_⟩
    · filter_upwards [hc,he] with ω h h'
      exact ((h.mono (show Icc s t ⊆ Ici 0 from fun _ hu => hs.trans hu.1)).integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr h'.symm
    · filter_upwards [hb,he] with ω h h'
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),
        integral_congr_ae (h'.mono fun _ e => congrArg norm e)]
      rwa [intervalIntegral.integral_of_le ht] at h
  have he' : (fun ω => ∫ u, Y (u,ω) ∂μ) =ᵐ[P] fun ω => ∫ u in s..t, F u ω := by
    filter_upwards [he] with ω h
    rw [intervalIntegral.integral_of_le ht]
    exact integral_congr_ae h
  refine ⟨hi.integral_prod_right.congr he',?_⟩
  have hi' : Integrable Y (μ.prod (P.restrict A)) := hi.mono_measure
    (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [← integral_congr_ae (ae_restrict_of_ae he'),
    ← integral_integral_swap (f := fun u ω => Y (u,ω)) hi']
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hi.prod_right_ae] with u hu h
  have E : (fun ω => Y (u,ω)) =ᵐ[P] F u :=
    hc.mono fun _ hw => drift_eq hw ⟨hs.trans hu.1.le,hu.2⟩
  rw [integral_congr_ae (ae_restrict_of_ae E)]
  exact hz u ⟨hu.1.le,hu.2⟩ (h.congr E)


theorem cut (hs : 0 ≤ s) (ht : s ≤ t) : uIcc s t ⊆ Ici 0 := by
  rw [uIcc_of_le ht]
  exact fun _ h => hs.trans h.1

theorem variation_bound {r m : ℝ → ℂ} (hs : 0 ≤ s) (ht : s ≤ t)
    (hr : ContinuousOn r (Ici 0)) (hm : ContinuousOn m (Ici 0))
    (hv : (∫ u in s..t, ‖r u‖) ≤ 1) (hc : 0 ≤ C) (hb : ∀ u ∈ Icc s t, ‖m u‖ ≤ C) :
    (∫ u in s..t, ‖r u * m u‖) ≤ C := by
  have H := (hr.mono (cut hs ht))
  refine (intervalIntegral.integral_mono_on ht
    (H.mul (hm.mono (cut hs ht))).norm.intervalIntegrable
    (H.norm.mul (continuousOn_const (c := C))).intervalIntegrable ?_).trans ?_
  · intro u hu
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_left (hb u hu) (norm_nonneg _)
  · simp only [Pi.mul_apply]; rw [intervalIntegral.integral_mul_const]
    exact mul_le_of_le_one_left hc hv

theorem remainder (h : Regular P ℱ M) (w : Weight P ℱ D R) (hs : 0 ≤ s)
    (ht : s ≤ t) (ha : MeasurableSet[ℱ s.toNNReal] A) :
    let Z := fun ω => ∫ u in s..t, R u ω * (M t ω - M u ω)
    Integrable Z P ∧ (∫ ω in A, Z ω ∂P) = 0 := by
  obtain ⟨C,hC,hb⟩ := h.bounded t (hs.trans ht)
  apply average_zero (F := fun u ω => R u ω * (M t ω - M u ω)) (C := C+C) hs ht
  · intro u hu
    exact ((w.speed u hu).mono (ℱ.le _) le_rfl).mul
      (((h.obs t (hs.trans ht)).mono (ℱ.le _) le_rfl).sub ((h.obs u hu).mono (ℱ.le _) le_rfl))
  · filter_upwards [h.paths,w.paths] with ω hm hw
    exact hw.2.1.mul (continuousOn_const.sub hm)
  · filter_upwards [h.paths,w.paths,hb] with ω hm hw hb'
    refine variation_bound hs ht hw.2.1 (continuousOn_const.sub hm)
      (hw.2.2.2.2 _ _ hs ht) (add_nonneg hC hC) fun u hu => ?_
    exact (norm_sub_le _ _).trans (add_le_add (hb' _ ⟨hs.trans ht,le_rfl⟩)
      (hb' _ ⟨hs.trans hu.1,hu.2⟩))
  · intro u hu hi
    exact h.cancel (hs.trans hu.1) hu.2 (w.speed u (hs.trans hu.1)) hi
      (ℱ.mono (Real.toNNReal_mono hu.1) _ ha)

end FlagAreas.Gaussian
