module

public import FlagAreas.Clock.Growth

/-! Inverting the exponential integral and identifying the clock derivative. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Clock

variable {f : ℝ → ℝ} {a s t : ℝ}

def inverse (f : ℝ → ℝ) := Function.invFun (elapsed f)

structure Regular (f : ℝ → ℝ) (a : ℝ) : Prop where
  cont : Continuous f
  pos : 0 < a
  limit : Tendsto (fun u => f u / u) atTop (𝓝 a)

namespace Regular

variable (h : Regular f a)
include h

theorem right {t : ℝ} (ht : elapsed f (-1) ≤ t) : elapsed f (inverse f t) = t := by
  obtain ⟨s,hs,hs'⟩ := ((unbounded h.cont h.pos h.limit).eventually (eventually_ge_atTop t) |>.and
    (eventually_ge_atTop (-1))).exists
  have hc : Continuous (elapsed f) := continuous_iff_continuousAt.mpr fun s =>
    (elapsed_deriv h.cont s).continuousAt
  obtain ⟨u,_,hu⟩ := intermediate_value_Icc hs' hc.continuousOn ⟨ht,hs⟩
  exact Function.invFun_eq ⟨u,hu⟩

theorem left (s : ℝ) : inverse f (elapsed f s) = s :=
  Function.leftInverse_invFun (strict h.cont).injective s

theorem zero : inverse f 0 = 0 := by simpa using h.left 0

theorem neg : elapsed f (-1) < 0 := by simpa using strict h.cont (show (-1:ℝ) < 0 by norm_num)

theorem eq (ht : 0 ≤ t) : elapsed f (inverse f t) = t := h.right (h.neg.le.trans ht)

theorem le_iff (ht : 0 ≤ t) : inverse f t ≤ s ↔ t ≤ elapsed f s := by
  rw [← (strict h.cont).le_iff_le,h.eq ht]

theorem nonneg (ht : 0 ≤ t) : 0 ≤ inverse f t := by
  rw [← (strict h.cont).le_iff_le,elapsed_zero,h.eq ht]
  exact ht

theorem increasing (hs : 0 ≤ s) (hst : s < t) : inverse f s < inverse f t := by
  rw [← (strict h.cont).lt_iff_lt,h.eq hs,h.eq (hs.trans hst.le)]
  exact hst

theorem contAt (ht : 0 ≤ t) : ContinuousAt (inverse f) t := by
  have he : ∀ᶠ u in 𝓝 t, elapsed f (inverse f u) = u :=
    (lt_mem_nhds (h.neg.trans_le ht)).mono fun u hu => h.right hu.le
  apply tendsto_order.mpr
  constructor
  · intro s hs
    have H := strict h.cont hs
    rw [h.eq ht] at H
    filter_upwards [he,lt_mem_nhds H] with u hu hl
    exact (strict h.cont).lt_iff_lt.mp (by rwa [hu])
  intro s hs
  have H := strict h.cont hs
  rw [h.eq ht] at H
  filter_upwards [he,gt_mem_nhds H] with u hu hl
  exact (strict h.cont).lt_iff_lt.mp (by rwa [hu])

theorem deriv (ht : 0 ≤ t) : HasDerivAt (inverse f) (exp (f (inverse f t)))⁻¹ t :=
  HasDerivAt.of_local_left_inverse (h.contAt ht) (elapsed_deriv h.cont _)
    (exp_pos _).ne' ((lt_mem_nhds (h.neg.trans_le ht)).mono fun _ hu => h.right hu.le)

theorem diverge : Tendsto (inverse f) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  filter_upwards [eventually_ge_atTop (elapsed f s),eventually_ge_atTop 0] with t hs ht
  rwa [← (strict h.cont).le_iff_le,h.eq ht]

theorem asymptotic : Tendsto (fun t => inverse f t / log t) atTop (𝓝 a⁻¹) := by
  refine (((growth h.cont h.pos h.limit).comp h.diverge).inv₀ h.pos.ne').congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp [h.eq ht]

end Regular

end FlagAreas.Clock
