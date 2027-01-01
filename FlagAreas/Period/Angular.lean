module

public import FlagAreas.Period.Exchange

/-! Composition in the angular coordinate at a fixed intermediate radius. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Period

variable {n : ℕ} {x y z : Coord n} {b t s : ℝ}

theorem char_sub (k : WindingIndex n) (v w : Coord n) :
    mFourier (-k) (wrap (v-w)) = mFourier (-k) (wrap v) * mFourier k (wrap w) := by
  rw [character,character,character,← Complex.exp_add]
  have hv : radians (v-w) = radians v - radians w := by simp [radians,smul_sub]
  have hk : frequency (-k) = -frequency k := by ext i;simp [frequency,grid]
  rw [hv,hk,inner_neg_right,inner_neg_right,inner_sub_left]
  push_cast
  ring_nf

def middle (b t s : ℝ) (x y v z : Coord n) :=
  ∫ w, (turns b t x z w : ℂ) * wrapped b s z y (wrap (v-w))

theorem middle_int (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hs : 0 < s)
    (hx : inside x) (hy : inside y) (hz : inside z) (v : Coord n) :
    Integrable (fun w => (turns b t x z w : ℂ) * wrapped b s z y (wrap (v-w))) := by
  have hc := wrapped_cont hn hb hs hz hy
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact (turns_int hn hb ht hx hz).ofReal.mul_bdd
    ((hc.comp ((wrap_cont n).comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (.of_forall fun _ => hC _ trivial)

theorem angular_sum (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hs : 0 < s)
    (hx : inside x) (hy : inside y) (hz : inside z) (v : Coord n) :
    HasSum (fun k : WindingIndex n => ∫ w, turns b t x z w * turns b s z y (v+grid k-w))
      (middle b t s x y v z).re := by
  rw [middle,← RCLike.re_to_complex,← integral_re (middle_int hn hb ht hs hx hy hz v)]
  apply integrate_nonneg
  · exact (middle_int hn hb ht hs hx hy hz v).re
  · intro k
    exact ((turns_cont hn hb ht hx hz).mul ((turns_cont hn hb hs hz hy).comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable
  · exact .of_forall fun _ _ => mul_nonneg (turns_nonneg hn hb ht hx hz _)
      (turns_nonneg hn hb hs hz hy _)
  filter_upwards [wrapped_sum hn hb hs hz hy v] with w hw
  change HasSum _ ((turns b t x z w : ℂ) * wrapped b s z y (wrap (v-w))).re
  rw [Complex.re_ofReal_mul]
  exact hw.mul_left _

theorem middle_series (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hs : 0 < s)
    (hx : inside x) (hy : inside y) (hz : inside z) (v : Coord n) :
    middle b t s x y v z = ∑' k : WindingIndex n, coefficient b t x z k *
      coefficient b s z y k * mFourier (-k) (wrap v) := by
  let F (k : WindingIndex n) (w : Coord n) := (turns b t x z w : ℂ) *
    (coefficient b s z y k * mFourier (-k) (wrap (v-w)))
  have hc := turns_cont hn hb ht hx hz
  have h (k : WindingIndex n) : Continuous (F k) :=
    hc.ofReal.mul (continuous_const.mul ((mFourier _).continuous.comp
      ((wrap_cont n).comp (continuous_const.sub continuous_id))))
  have he : middle b t s x y v z = ∫ w, ∑' k, F k w := by
    simp only [middle,wrapped,series,F,tsum_mul_left]
  rw [he,integrate_fourier (turns_int hn hb ht hx hz) (coeff_sum hn hb hs hz hy).norm
    (fun k => (h k).aestronglyMeasurable)]
  · apply tsum_congr
    intro k
    have H := turns_char hn hb ht hx hz (frequency k)
    simp_rw [← character] at H
    have he' (w : Coord n) : F k w = (turns b t x z w * mFourier k (wrap w)) *
        (coefficient b s z y k * mFourier (-k) (wrap v)) := by
      unfold F
      rw [char_sub]
      ring
    simp_rw [he',integral_mul_const,H,coefficient]
    ring
  · filter_upwards with w k
    simp only [F,norm_mul,char_norm,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (turns_nonneg hn hb ht hx hz w)]
    exact (mul_comm _ _).le

end FlagAreas.Period
