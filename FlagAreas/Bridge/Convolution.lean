module

public import FlagAreas.Bridge.Density

/-! Composition in the winding variable by Fourier inversion. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.Bridge

variable {n : ℕ} {u x y : Coord n} {r b t s : ℝ}

open Inversion

theorem wave_sub (v w z : State n) :
    wave (v-w) z = wave v z * Complex.exp (↑(inner ℝ w (scale z)) * Complex.I) := by
  rw [wave,wave,← Complex.exp_add,scale,inner_sub_left,real_inner_smul_right]
  push_cast
  ring_nf

theorem convolve (μ : Measure (State n)) [IsProbabilityMeasure μ] {f : State n → ℂ}
    (hc : Continuous f) (hi : Integrable (fun z => f (scale z))) (v : State n) :
    ∫ w, inverse f (v-w) ∂μ = inverse (fun z => charFun μ z * f z) v := by
  let G (p : State n × State n) := wave (v-p.1) p.2 * f (scale p.2)
  have hg : Integrable G (μ.prod volume) := by
    have H := (integrable_const (μ := μ) (1:ℝ)).mul_prod hi.norm
    exact H.mono' (show Continuous G by unfold G wave scale;fun_prop).aestronglyMeasurable
      (.of_forall fun p => by simp [G,wave_norm])
  have he (w : State n) : inverse f (v-w) = ∫ z, (G (w,z)).re := by
    have h : Integrable (fun z => wave (v-w) z * f (scale z)) :=
      hi.norm.mono' (show Continuous (fun z => wave (v-w) z * f (scale z)) by
        unfold wave scale;fun_prop).aestronglyMeasurable (.of_forall fun z => by simp [wave_norm])
    exact (integral_re h).symm
  simp_rw [he]
  rw [integral_integral_swap hg.re,inverse,← RCLike.re_to_complex,← integral_re]
  · apply integral_congr_ae
    filter_upwards [hg.prod_left_ae] with z hz
    erw [integral_re hz,charFun_apply,← integral_mul_const,← integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with w
    simp [G,wave_sub,mul_assoc]
  · apply hi.norm.mono'
    · exact (show Continuous (fun z => wave v z * (charFun μ (scale z) * f (scale z))) by
        unfold wave scale;fun_prop).aestronglyMeasurable
    filter_upwards with z
    rw [norm_mul,wave_norm,one_mul,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_charFun_le_one _)

theorem angular (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hs : 0 < s)
    (hx : inside x) (hy : inside y) {z : Coord n} (hz : inside z) (v : State n) :
    ∫ w, pdf b t x z w * pdf b s z y (v-w) =
      inverse (fun u => phi b t x z u * phi b s z y u) v := by
  obtain ⟨hp,he,hg⟩ := density_law hn hx hz ht hb
  have H := convolve (measure b t x z) (phi_cont hn hz hy hs b) (integrable hn hz hy hs hb) v
  rw [he] at H
  have hc : Continuous (pdf b t x z) := inverse_cont (integrable hn hx hz ht hb)
  rw [← H,measure,integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun w => by dsimp only;rw [ENNReal.toReal_ofReal (hg w),smul_eq_mul];rfl)

end FlagAreas.Bridge
