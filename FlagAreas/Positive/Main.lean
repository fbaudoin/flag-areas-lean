module

public import FlagAreas.Positive.Entire
public import FlagAreas.Period.Pointwise

/-! Strict positivity on the whole covering and in every winding sector. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet
open FlagAreas.Bridge
open scoped RealInnerProductSpace

@[expose] public noncomputable section

namespace FlagAreas.Positive

variable {n : ℕ} {u x y : Coord n} {r b t s : ℝ}

open Period Spectral
variable {μ : Measure (Coord n)} {z : Coord n}

def product (b t : ℝ) (x y v z w : Coord n) :=
  turns b t x z w * turns b t z y (v-w)

theorem product_pos (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (hy : inside y) (hz : inside z) (v : Coord n) :
    0 < ∫ w, product b t x y v z w := by
  have hc : Continuous (product b t x y v z) :=
    (turns_cont hn hb ht hx hz).mul
      ((turns_cont hn hb ht hz hy).comp (continuous_const.sub continuous_id))
  have hp (w : Coord n) : 0 ≤ product b t x y v z w :=
    mul_nonneg (turns_nonneg hn hb ht hx hz _) (turns_nonneg hn hb ht hz hy _)
  have hi : Integrable (product b t x y v z) := by
    refine (middle_int hn hb ht ht hx hy hz v).re.mono' hc.aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_of_nonneg (hp w)]
    change _ ≤ ((turns b t x z w : ℂ) * wrapped b t z y (wrap (v-w))).re
    rw [Complex.re_ofReal_mul]
    apply mul_le_mul_of_nonneg_left _ (turns_nonneg hn hb ht hx hz _)
    have H := pointwise hn hb ht hz hy (v-w)
    have h := H.summable.le_tsum (0 : WindingIndex n) (fun _ _ => turns_nonneg hn hb ht hz hy _)
    rw [H.tsum_eq,show grid (0 : WindingIndex n) = 0 by ext;simp [grid],add_zero] at h
    exact h
  have h : ∀ᶠ a : ℝ in 𝓝 1, 0 < turns b t z y (v-a • v) := by
    have H : Continuous (fun a : ℝ => turns b t z y (v-a • v)) :=
      (turns_cont hn hb ht hz hy).comp (by fun_prop)
    exact H.continuousAt.eventually (lt_mem_nhds (by simpa using turns_zero hn hb ht hz hy))
  obtain ⟨a,ha,ha'⟩ := ((frequent hn hx hz ht hb (radians v)).and_eventually h).exists
  have he : radians (a • v) = a • radians v := by
    unfold radians
    rw [smul_comm a]
    rfl
  have h1 : 0 < turns b t x z (a • v) := by
    rw [turns,he]
    exact mul_pos (mul_pos (by positivity) (transition_pos hn _ hx.simplex hz.simplex ht)) ha
  exact integral_pos_of_integrable_nonneg_ne_zero hc hi hp (mul_pos h1 ha').ne'


theorem turns_pos (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (hy : inside y) (v : Coord n) : 0 < turns b t x y v := by
  have hn' : 0 < n := by omega
  obtain ⟨μ,_,ref⟩ := reference_exists hn'
  have := ref.probability 0 hn'
  have hh := half_pos ht
  let f (z : Coord n) := ∫ w, product b (t/2) x y v z w
  have he : (∫ z, f z ∂law 0 μ) = turns b t x y v := by
    simpa only [add_halves,f,product] using turns_semigroup ref hn hb hh hh hx hy v
  have hp : ∀ᵐ z ∂law 0 μ, 0 < f z :=
    (ref.law_inside 0).mono fun _ hz => product_pos hn hb hh hx hy hz v
  have hm : Measurable (fun p : Coord n × Coord n => product b (t/2) x y v p.1 p.2) :=
    (turns_meas hn' _ _ measurable_const measurable_fst measurable_snd).mul
      (turns_meas hn' _ _ measurable_fst measurable_const (by fun_prop))
  have hi : Integrable f (law 0 μ) := by
    refine (middle_integral ref hn hb hh hh hx hy v).1.re.mono'
      hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [ref.law_inside 0,hp] with z hz h
    rw [Real.norm_of_nonneg h.le]
    have H := angular_sum hn hb hh hh hx hy hz v
    have H' := H.summable.le_tsum (0 : WindingIndex n) (fun _ _ =>
      integral_nonneg fun _ => mul_nonneg (turns_nonneg hn hb hh hx hz _)
        (turns_nonneg hn hb hh hz hy _))
    rw [H.tsum_eq,show grid (0 : WindingIndex n) = 0 by ext;simp [grid],add_zero] at H'
    exact H'
  rw [← he,integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) hi]
  have h : Function.support f =ᵐ[law 0 μ] univ :=
    hp.mono fun z hz => ⟨fun _ => trivial,fun _ => hz.ne'⟩
  rw [measure_congr h,measure_univ]
  exact zero_lt_one

theorem sector (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (k : WindingIndex n) : 0 < loopWeight b t x k :=
  div_pos (turns_pos hn hb ht hx hx _) (kernel_pos hn hb ht hx hx)

theorem heat_pos (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (hy : inside y) (v : Coord n) : 0 < Period.kernel b t x y v := by
  have H := pointwise hn hb ht hx hy v
  rw [← H.tsum_eq]
  exact H.summable.tsum_pos (fun _ => turns_nonneg hn hb ht hx hy _) 0
    (turns_pos hn hb ht hx hy _)


theorem pdf_pos (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (hy : inside y) (v : State n) : 0 < Bridge.pdf b t x y v := by
  let w : Coord n := WithLp.ofLp ((2*π : ℝ)⁻¹ • v)
  have he : radians w = v := by
    exact smul_inv_smul₀ (by positivity : (2*π : ℝ) ≠ 0) v
  have H := turns_pos hn hb ht hx hy w
  rw [turns,he] at H
  exact pos_of_mul_pos_right H (mul_nonneg (by positivity)
    (transition_pos hn _ hx.simplex hy.simplex ht).le)

end FlagAreas.Positive
