module

public import FlagAreas.Berger.Brownian

/-! Logarithmic growth of positive exponential integrals. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Clock

variable {f : ℝ → ℝ} {a s t : ℝ}

def elapsed (f : ℝ → ℝ) (s : ℝ) := ∫ u in (0:ℝ)..s, exp (f u)

theorem elapsed_deriv (hc : Continuous f) (s : ℝ) :
    HasDerivAt (elapsed f) (exp (f s)) s :=
  intervalIntegral.integral_hasDerivAt_right ((show Continuous (fun s => exp (f s)) from Real.continuous_exp.comp hc).intervalIntegrable _ _)
    ((show Continuous (fun s => exp (f s)) from Real.continuous_exp.comp hc).stronglyMeasurableAtFilter _ _) (show Continuous (fun s => exp (f s)) from Real.continuous_exp.comp hc).continuousAt

theorem strict (hc : Continuous f) : StrictMono (elapsed f) :=
  strictMono_of_deriv_pos fun s => by rw [(elapsed_deriv hc s).deriv];exact exp_pos _

@[simp] theorem elapsed_zero (f : ℝ → ℝ) : elapsed f 0 = 0 := by simp [elapsed]

theorem elapsed_pos (hc : Continuous f) (hs : 0 < s) : 0 < elapsed f s :=
  (elapsed_zero f) ▸ strict hc hs

theorem lower (hc : Continuous f) (hf : Tendsto (fun u => f u / u) atTop (𝓝 a))
    {r : ℝ} (hr : 0 < r) (hra : r < a) :
    ∀ᶠ s in atTop, exp (r*(s-1)) ≤ elapsed f s := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hf.eventually (lt_mem_nhds hra))
  filter_upwards [eventually_ge_atTop (T+1),eventually_gt_atTop 1] with s hst hs
  have H := intervalIntegral.integral_mono_on (μ := volume) (show s-1 ≤ s by linarith)
    (intervalIntegrable_const (c := exp (r*(s-1)))) ((show Continuous (fun s => exp (f s)) from Real.continuous_exp.comp hc).intervalIntegrable _ _) (by
      intro u hu
      apply exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_left hu.1 hr.le).trans
        ((lt_div_iff₀ (by linarith [hu.1] : 0 < u)).mp (hT u (by linarith [hu.1]))).le)
  rw [intervalIntegral.integral_const,show s-(s-1) = 1 by ring,one_smul] at H
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((show Continuous (fun s => exp (f s)) from Real.continuous_exp.comp hc).intervalIntegrable 0 (s-1)) ((show Continuous (fun s => exp (f s)) from Real.continuous_exp.comp hc).intervalIntegrable (s-1) s)
  rw [elapsed,← he]
  exact H.trans (le_add_of_nonneg_left (elapsed_pos hc (by linarith : 0 < s-1)).le)

theorem upper (hc : Continuous f) (hf : Tendsto (fun u => f u / u) atTop (𝓝 a))
    {r : ℝ} (hr : 0 < r) (hra : a < r) :
    ∀ᶠ s in atTop, elapsed f s ≤ s * exp (r*s) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hf.eventually (gt_mem_nhds hra))
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := max T 1)).exists_bound_of_continuousOn
    hc.continuousOn
  filter_upwards [eventually_ge_atTop (C/r),eventually_gt_atTop 0] with s hst hs
  have H := intervalIntegral.integral_mono_on (μ := volume) hs.le ((show Continuous (fun s => exp (f s)) from Real.continuous_exp.comp hc).intervalIntegrable 0 s)
    (intervalIntegrable_const (c := exp (r*s))) (by
      intro u hu
      apply exp_le_exp.mpr
      rcases le_or_gt u (max T 1) with h|h
      · exact (le_abs_self _).trans ((hC u ⟨hu.1,h⟩).trans ((div_le_iff₀' hr).mp hst))
      · exact ((div_lt_iff₀ (show 0 < u by linarith [le_max_right T (1:ℝ)])).mp
          (hT u ((le_max_left _ _).trans h.le))).le.trans (mul_le_mul_of_nonneg_left hu.2 hr.le))
  simpa only [elapsed,intervalIntegral.integral_const,sub_zero,smul_eq_mul] using H

theorem growth (hc : Continuous f) (ha : 0 < a) (hf : Tendsto (fun u => f u / u) atTop (𝓝 a)) :
    Tendsto (fun s => log (elapsed f s) / s) atTop (𝓝 a) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · obtain ⟨r,hr,hra⟩ := exists_between (max_lt hb ha)
    have h : Tendsto (fun s : ℝ => r - r/s) atTop (𝓝 (r-0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at h
    filter_upwards [lower hc hf (lt_of_le_of_lt (le_max_right _ _) hr) hra,
      h.eventually (lt_mem_nhds ((le_max_left _ _).trans_lt hr)),eventually_gt_atTop 0]
      with s hs h' hp
    have H := Real.log_le_log (exp_pos _) hs
    rw [log_exp] at H
    change r - r/s > b at h'
    exact h'.trans_le (by rw [le_div_iff₀ hp];field_simp;linarith)
  · obtain ⟨r,hr,hra⟩ := exists_between hb
    have h : Tendsto (fun s : ℝ => log s / s + r) atTop (𝓝 (0+r)) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.add_const _
    rw [zero_add] at h
    filter_upwards [upper hc hf (ha.trans hr) hr,h.eventually (gt_mem_nhds hra),
      eventually_gt_atTop 0] with s hs h' hp
    have H := Real.log_le_log (elapsed_pos hc hp) hs
    rw [log_mul hp.ne' (exp_pos _).ne',log_exp] at H
    exact lt_of_le_of_lt (by rw [div_le_iff₀ hp];field_simp;linarith) h'

theorem unbounded (hc : Continuous f) (ha : 0 < a) (hf : Tendsto (fun u => f u / u) atTop (𝓝 a)) :
    Tendsto (elapsed f) atTop atTop := by
  have H : Tendsto (fun s : ℝ => s-1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b+1)] with s h
    linarith
  exact tendsto_atTop_mono' _ (lower hc hf (half_pos ha) (half_lt_self ha))
    (Real.tendsto_exp_atTop.comp (H.const_mul_atTop (half_pos ha)))

end FlagAreas.Clock
