module

public import FlagAreas.Bridge.Fourier

/-! Chapman–Kolmogorov for the lifted kernel at fixed endpoints. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.Bridge

variable {n : ℕ} {u x y : Coord n} {r b t s : ℝ}

open Inversion

variable {μ : Measure (Coord n)} [IsFiniteMeasure μ]

theorem inverse_swap {F : Coord n → State n → ℂ}
    (hi : Integrable (fun p : Coord n × State n => F p.1 (scale p.2)) (μ.prod volume))
    (v : State n) :
    ∫ z, inverse (F z) v ∂μ = inverse (fun u => ∫ z, F z u ∂μ) v := by
  let G (p : Coord n × State n) := wave v p.2 * F p.1 (scale p.2)
  have hg : Integrable G (μ.prod volume) :=
    hi.norm.mono' ((show Continuous (fun p : Coord n × State n => wave v p.2) by
      unfold wave;fun_prop).aestronglyMeasurable.mul hi.1)
        (.of_forall fun p => by simp [G,wave_norm])
  calc
    _ = ∫ z, ∫ w, (G (z,w)).re ∂volume ∂μ := by
      apply integral_congr_ae
      filter_upwards [hg.prod_right_ae] with z hz
      exact (integral_re hz).symm
    _ = (∫ w, ∫ z, G (z,w) ∂μ).re := by
      rw [integral_integral_swap hg.re,← RCLike.re_to_complex,← integral_re hg.integral_prod_right]
      apply integral_congr_ae
      filter_upwards [hg.prod_left_ae] with w hw
      exact integral_re hw
    _ = _ := by simp only [G,inverse,integral_const_mul]

omit [IsFiniteMeasure μ] in
theorem fourier_product (ref : Reference μ) (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hs : 0 < s) (hx : inside x) (hy : inside y) :
    Integrable (fun p : Coord n × State n =>
      fourier b t x p.1 (scale p.2) * fourier b s p.1 y (scale p.2)) (μ.prod volume) := by
  have H := joint_semigroup ref hn (0 : Coord n) hx.simplex hy.simplex 0 ht hs
  have hi := Integrable.of_integral_ne_zero
    (H.trans_ne (joint_pos hn _ hx hy _ (add_pos ht hs)).ne')
  have hh : Measurable (fun p : Coord n × State n => scale p.2) := by
    unfold scale;fun_prop
  have hn' : 0 < n := by omega
  apply (hi.mul_prod (Winding.integrable_envelope hb ht)).mono'
    (((fourier_meas hn' b t measurable_const measurable_fst hh).mul
      (fourier_meas hn' b s measurable_fst measurable_const hh)).aestronglyMeasurable)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ref.support] with p hz
  have he : Winding.envelope b s (scale p.2) ≤ 1 := by
    unfold Winding.envelope Berger.floorRate
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rw [Pi.mul_apply,norm_mul]
  have h := (fourier_bound hn hz hy hs b (scale p.2)).trans
    (mul_le_of_le_one_right (joint_pos hn _ hz hy _ hs).le he)
  apply (mul_le_mul (fourier_bound hn hx hz ht b (scale p.2)) h (norm_nonneg _)
    (mul_nonneg (joint_pos hn _ hx hz _ ht).le (Real.exp_pos _).le)).trans
  exact le_of_eq (mul_right_comm _ _ _)

theorem lifted_semigroup (ref : Reference μ) (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hs : 0 < s) (hx : inside x) (hy : inside y) (v : State n) :
    ∫ z, ∫ w, lift b t x z w * lift b s z y (v-w) ∂volume ∂μ =
      lift b (t+s) x y v := by
  let F (z : Coord n) (u : State n) := fourier b t x z u * fourier b s z y u
  have he (u : State n) : ∫ z, F z u ∂μ = fourier b (t+s) x y u := by
    simp_rw [F,fourier,← Complex.ofReal_mul,integral_complex_ofReal,
      joint_semigroup ref hn _ hx.simplex hy.simplex _ ht hs]
  rw [lifted_inverse hn hx hy (add_pos ht hs),← show (fun u => ∫ z, F z u ∂μ) =
    fourier b (t+s) x y from funext he,← inverse_swap (F := F)
      (fourier_product ref hn hb ht hs hx hy)]
  exact integral_congr_ae (ref.support.mono fun z hz => lift_angular hn hb ht hs hx hy hz v)

end FlagAreas.Bridge
