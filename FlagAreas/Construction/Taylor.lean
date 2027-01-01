module

public import FlagAreas.Construction.Complex

/-! Uniform Taylor control along a compact family of scalar curves. -/

open Filter Topology Set Metric

@[expose] public noncomputable section

namespace FlagAreas.Construction

theorem remainder_bound {f g h : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (h t) t) {s ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ t, |t| ≤ |s| → |h t - h 0| ≤ ε) :
    |f s - f 0 - s * g 0 - s^2 / 2 * h 0| ≤ ε * s^2 := by
  let R (t : ℝ) := f t - f 0 - t * g 0 - t^2 / 2 * h 0
  let V (t : ℝ) := g t - g 0 - t * h 0
  have hr (t : ℝ) : HasDerivAt R (V t) t := by
    unfold R V
    convert (((hf t).sub_const (f 0)).sub ((hasDerivAt_id' t).mul_const (g 0))).sub
      ((((hasDerivAt_id' t).pow 2).div_const 2).mul_const (h 0)) using 1
    ring
  have hv (t : ℝ) : HasDerivAt V (h t - h 0) t := by
    convert ((hg t).sub_const (g 0)).sub ((hasDerivAt_id' t).mul_const (h 0)) using 1; ring
  have hz : (0:ℝ) ∈ closedBall 0 |s| := mem_closedBall_self (abs_nonneg _)
  have hc := convex_closedBall (0:ℝ) |s|
  have H (t : ℝ) (ht : t ∈ closedBall 0 |s|) : ‖V t‖ ≤ ε * |s| := by
    have H' := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hv u).hasDerivWithinAt)
      (fun u hu => hb u (by simpa [mem_closedBall, Real.dist_eq] using hu)) hc hz ht
    have H₀ : V 0 = 0 := by simp [V]
    rw [H₀, sub_zero, sub_zero, Real.norm_eq_abs t] at H'
    exact H'.trans (mul_le_mul_of_nonneg_left
      (by simpa [mem_closedBall, Real.dist_eq] using ht) hε)
  have H' := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hr u).hasDerivWithinAt) H hc hz
    (show s ∈ closedBall (0:ℝ) |s| by simp [mem_closedBall])
  simpa [R, Real.norm_eq_abs, mul_assoc, ← sq] using H'

variable {X : Type*} [MetricSpace X] [CompactSpace X]

structure Curves (f g h : X → ℝ → ℝ) : Prop where
  first : ∀ x t, HasDerivAt (f x) (g x t) t
  second : ∀ x t, HasDerivAt (g x) (h x t) t
  cont : Continuous (Function.uncurry h)

theorem Curves.symmetric {f g h : X → ℝ → ℝ} (hc : Curves f g h)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x,
      |(f x (r n) + f x (-r n))/2 - f x 0 - (r n)^2 / 2 * h x 0| ≤ ε * (r n)^2 := by
  have K : IsCompact ((univ : Set X) ×ˢ Icc (-1:ℝ) 1) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (K.uniformContinuousOn_of_continuous hc.cont.continuousOn) ε hε
  filter_upwards [hr.eventually (Metric.ball_mem_nhds _ hd),
    hr.eventually (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)] with n hn hn' x
  have hb (t : ℝ) (ht : |t| ≤ |r n|) : |h x t - h x 0| ≤ ε := by
    have hu : t ∈ Icc (-1:ℝ) 1 :=
      abs_le.mp (ht.trans (abs_lt.mpr hn').le)
    have hz : |t| < δ := ht.trans_lt (by simpa [mem_ball, Real.dist_eq] using hn)
    exact (hδ (x,t) ⟨mem_univ _,hu⟩ (x,0) ⟨mem_univ _,by simp⟩
      (by simp [Prod.dist_eq, hz])).le
  have H := remainder_bound (hc.first x) (hc.second x) hε.le hb
  have H' := remainder_bound (hc.first x) (hc.second x) (s := -r n) hε.le
    (by simpa only [abs_neg] using hb)
  rw [abs_le] at H H' ⊢
  constructor <;> linarith

end FlagAreas.Construction
