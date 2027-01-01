module

public import FlagAreas.Construction.Drift

/-! The right derivative of a cylinder expectation under the limiting law. -/

open Filter MeasureTheory Topology Set
open FlagAreas.Construction.Dyadic

@[expose] public noncomputable section

namespace FlagAreas.Construction

variable {S D : Type*} [Fintype D] [Nonempty D] [MetricSpace S] [CompactSpace S]
    {a : S} {J : ℕ → S → D → S} {P : Measure (Raw ℝ S)}
    {l : Filter ℕ} [l.NeBot] {q : S → S → ℝ} {C : ℝ} {F G : S → ℝ}
    {H : Raw ℝ S → ℝ} {s t : ℝ}

structure Test (s : ℝ) (H : Raw ℝ S → ℝ) : Prop where
  continuous : Continuous H
  bound : ∀ x, |H x| ≤ 1
  past : ∀ x y, (∀ u, u ∈ Icc 0 s → Raw.eval u x = Raw.eval u y) → H x = H y

omit [CompactSpace S] in
theorem Test.mono (h : Test s H) (hst : s ≤ t) : Test t H :=
  ⟨h.continuous,h.bound,fun x y he => h.past x y fun u hu => he u ⟨hu.1,hu.2.trans hst⟩⟩

def obs (P : Measure (Raw ℝ S)) (H : Raw ℝ S → ℝ) (F : S → ℝ) (t : ℝ) :=
  ∫ x, H x * F (Raw.eval t x) ∂P

theorem Limit.expansion (h : Limit a J P l) (b : Control J q C)
    (hF : Continuous F) (hG : Continuous G) (hc : Consistent J F G)
    (hp : Test s H) (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ t ≥ s,
      |obs P H F t - obs P H F s - (t-s) * obs P H G s| ≤
        2 * ε * (t-s) + K * (t-s)^2 := by
  obtain ⟨B,hB,hg⟩ := modulus b.dominates hG hε
  refine ⟨B * C, fun t ht => ?_⟩
  have hw (f : S → ℝ) (hf : Continuous f) (r : ℝ) :
      Tendsto (fun n => obs (laws a J n) H f r) l (𝓝 (obs P H f r)) :=
    h.weak _ (hp.continuous.mul (hf.comp (Raw.continuous_eval r)))
  have hd := ((sample_limit (hs.trans ht)).sub (sample_limit hs)).mono_left h.finer
  apply le_of_tendsto_of_tendsto
    (((hw F hF t).sub (hw F hF s)).sub (hd.mul (hw G hG s))).abs
    ((hd.const_mul (2 * ε)).add ((hd.pow 2).const_mul (B * C)))
  filter_upwards [(b.bounds ε hε).filter_mono h.finer, (hc ε hε).filter_mono h.finer,
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)).filter_mono h.finer]
    with n hn hfn hnt
  have hh : Walk.Past (idx n s) (fun x : ℕ → S => H (Raw.mk (fun u => x (idx n u)))) :=
    fun x y he => hp.past _ _ (fun u hu => he _ (idx_mono n hu.2))
  unfold obs laws
  simp only [Walk.integral_law, Raw.eval_mk, ← elapsed]
  exact Walk.drift a (J n) hn hfn hB hg (idx_mono n ht) (idx_bound hnt n) hh
    (fun x => hp.bound _)

theorem Limit.deriv (h : Limit a J P l) (b : Control J q C)
    (hF : Continuous F) (hG : Continuous G) (hc : Consistent J F G)
    (hp : Test s H) (hs : 0 ≤ s) :
    HasDerivWithinAt (obs P H F) (obs P H G s) (Ioi s) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl s), Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K,hK⟩ := h.expansion b hF hG hc hp hs (show 0 < ε/4 by positivity)
  have he : ∀ᶠ t in 𝓝[>] s, K * (t - s) < ε/2 := by
    have hu : Tendsto (fun t => K * (t - s)) (𝓝[>] s) (𝓝 (K * (s - s))) :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const s).const_mul K
    exact hu.eventually (gt_mem_nhds (by simpa using half_pos hε))
  filter_upwards [he, self_mem_nhdsWithin] with t ht ht'
  have hd : 0 < t - s := sub_pos.mpr ht'
  rw [Real.dist_eq, slope_def_field, div_sub' hd.ne', abs_div, abs_of_pos hd,
    div_lt_iff₀ hd]
  linarith [hK t (sub_pos.mp hd).le, mul_lt_mul_of_pos_right ht hd]

variable [MeasurableSpace S] [BorelSpace S] [IsProbabilityMeasure P]

structure Version (P : Measure (Raw ℝ S)) (Y : ℝ → Raw ℝ S → S) : Prop where
  meas : ∀ t, Measurable (Y t)
  cont : ∀ ω, ContinuousOn (fun t => Y t ω) (Ici 0)
  eq : ∀ t, 0 ≤ t → Raw.eval t =ᵐ[P] Y t

theorem Limit.version (h : Limit a J P l) (b : Control J q C) :
    ∃ Y, Version P Y := by
  let : Nonempty S := ⟨a⟩
  obtain ⟨Y,hm,hu,he⟩ := (h.fourth b).modification
  exact ⟨Y,hm,hu,he⟩

variable {Y : ℝ → Raw ℝ S → S}

theorem Version.continuous_obs (hv : Version P Y) (hp : Test s H) (hF : Continuous F) :
    ContinuousOn (obs P H F) (Ici 0) := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hc : ContinuousOn (fun t => ∫ x, H x * F (Y t x) ∂P) (Ici 0) := by
    refine continuousOn_of_dominated (bound := fun _ => M)
      (fun t _ => (hp.continuous.measurable.mul
        (hF.measurable.comp (hv.meas t))).aestronglyMeasurable)
      (fun t _ => ae_of_all _ fun x => ?_) (integrable_const _) (ae_of_all _ fun x => ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hp.bound x)).trans (hM _ (mem_univ _))
    · exact continuousOn_const.mul (hF.comp_continuousOn (hv.cont x))
  apply hc.congr
  intro t ht
  apply integral_congr_ae
  filter_upwards [hv.eq t ht] with x hx
  rw [hx]

theorem Limit.integrated (h : Limit a J P l) (b : Control J q C) (hv : Version P Y)
    (hF : Continuous F) (hG : Continuous G) (hc : Consistent J F G)
    (hp : Test s H) (hs : 0 ≤ s) (ht : s ≤ t) :
    (∫ u in s..t, obs P H G u) = obs P H F t - obs P H F s := by
  have hsub : Icc s t ⊆ Ici 0 := fun _ hu => hs.trans hu.1
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    ((hv.continuous_obs hp hF).mono hsub)
  · exact fun u hu => h.deriv b hF hG hc (hp.mono hu.1.le) (hs.trans hu.1.le)
  · exact ((hv.continuous_obs hp hG).mono hsub).intervalIntegrable_of_Icc ht

end FlagAreas.Construction
