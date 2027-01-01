module

public import FlagAreas.Construction.Derivative
public import FlagAreas.Localization

/-! Passing from expected drift to the compensated observable on continuous paths. -/

open Filter MeasureTheory Topology Set

@[expose] public noncomputable section

namespace FlagAreas.Construction

variable {S : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : Measure (Raw ℝ S)} [IsProbabilityMeasure P] {Y : ℝ → Raw ℝ S → S}
    {F G : S → ℝ} {H : Raw ℝ S → ℝ} {s t : ℝ}

def comp (Y : ℝ → Raw ℝ S → S) (F G : S → ℝ) :=
  compensated (fun t x => F (Y t x)) (fun t x => G (Y t x))

theorem Version.weighted (hv : Version P Y) (hp : Test s H)
    (hF : Continuous F) (hG : Continuous G) (ht : 0 ≤ t) :
    Integrable (fun x => H x * comp Y F G t x) P ∧
    (∫ x, H x * comp Y F G t x ∂P) = obs P H F t - ∫ u in (0:ℝ)..t, obs P H G u := by
  let f (u : ℝ) (x : Raw ℝ S) := H x * G (Y (max u 0) x)
  have hc : ∀ x, Continuous (fun u => f u x) := fun x => continuous_const.mul
    (hG.comp ((hv.cont x).comp_continuous (continuous_id.max continuous_const)
      fun u => le_max_right u 0))
  have hm : ∀ u, Measurable (f u) := fun u =>
    hp.continuous.measurable.mul (hG.measurable.comp (hv.meas _))
  have hi : Integrable (Function.uncurry f) ((volume.restrict (Ioc 0 t)).prod P) := by
    obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
    refine Integrable.of_bound (measurable_uncurry_of_continuous_of_measurable hc hm
      ).aestronglyMeasurable M (ae_of_all _ fun z => ?_)
    change ‖H z.2 * G _‖ ≤ M
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hp.bound _)).trans (hM _ (mem_univ _))
  have hf : (fun x => H x * F (Y t x)) =ᵐ[P] fun x => H x * F (Raw.eval t x) := by
    filter_upwards [hv.eq t ht] with x hx
    rw [hx]
  have hfi := ((hp.continuous.mul (hF.comp (Raw.continuous_eval t))
    ).integrable_of_hasCompactSupport (μ := P) (.of_compactSpace _)).congr hf.symm
  have he : (fun x => H x * comp Y F G t x) = fun x =>
      H x * F (Y t x) - ∫ u in Ioc 0 t, f u x := by
    funext x
    simp only [comp, compensated, accumulated, mul_sub, intervalIntegral.integral_of_le ht,
      f, integral_const_mul]
  rw [he]
  refine ⟨hfi.sub hi.integral_prod_right, ?_⟩
  have hir : Integrable (fun x => ∫ u in Ioc 0 t, f u x) P := hi.integral_prod_right
  rw [integral_sub hfi hir, integral_congr_ae hf,
    ← integral_integral_swap hi, intervalIntegral.integral_of_le ht]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  apply integral_congr_ae
  filter_upwards [hv.eq u hu.1.le] with x hx
  simp only [f, max_eq_left hu.1.le, hx]

theorem Version.integrable (hv : Version P Y) (hF : Continuous F)
    (hG : Continuous G) (ht : 0 ≤ t) : Integrable (comp Y F G t) P := by
  have hp : Test 0 (fun _ : Raw ℝ S => (1:ℝ)) :=
    ⟨continuous_const, by simp, fun _ _ _ => rfl⟩
  simpa only [one_mul] using (hv.weighted hp hF hG ht).1

variable {D : Type*} [Fintype D] [Nonempty D] {a : S} {J : ℕ → S → D → S}
    {l : Filter ℕ} [l.NeBot] {q : S → S → ℝ} {C : ℝ}

theorem Limit.zero (h : Limit a J P l) (b : Control J q C) (hv : Version P Y)
    (hF : Continuous F) (hG : Continuous G) (hc : Consistent J F G)
    (hp : Test s H) (hs : 0 ≤ s) (ht : s ≤ t) :
    (∫ x, H x * (comp Y F G t x - comp Y F G s x) ∂P) = 0 := by
  obtain ⟨is,es⟩ := hv.weighted hp hF hG hs
  obtain ⟨it,et⟩ := hv.weighted hp hF hG (hs.trans ht)
  have hi {v w : ℝ} (hv' : 0 ≤ v) (hw : v ≤ w) :
      IntervalIntegrable (obs P H G) volume v w :=
    ((hv.continuous_obs hp hG).mono
      (show Icc v w ⊆ Ici 0 from fun _ hu => hv'.trans hu.1)).intervalIntegrable_of_Icc hw
  simp only [mul_sub]
  rw [integral_sub it is, et, es, ← intervalIntegral.integral_add_adjacent_intervals
    (hi le_rfl hs) (hi hs ht), h.integrated b hv hF hG hc hp hs ht]
  ring

end FlagAreas.Construction
