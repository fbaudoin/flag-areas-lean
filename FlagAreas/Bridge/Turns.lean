module

public import FlagAreas.Bridge.Semigroup

/-! Angles in turns, with uniform simplex probability and Lebesgue measure on the lift. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.Bridge

variable {n : ℕ} {u x y : Coord n} {r b t s : ℝ}

def radians (v : Coord n) : State n := (2*π : ℝ) • WithLp.toLp 2 v

def turns (b t : ℝ) (x y v : Coord n) :=
  (2*π)^n * transition 0 x y t * pdf b t x y (radians v)

theorem turns_eq (hn : 0 < n) (b t : ℝ) (x y v : Coord n) :
    turns b t x y v =
      (2*π)^n * normConst (params (0 : Coord n)) * lift b t x y (radians v) := by
  rw [turns,lift,joint_zero]
  have := base_pos (0 : Coord n) hn
  field_simp

theorem turns_symm (b t : ℝ) (x y v : Coord n) :
    turns b t y x (-v) = turns b t x y v := by
  have he : radians (-v) = -radians v := by simp [radians]
  rw [turns,he,pdf_even,pdf_symm,transition_symm,turns]

theorem turns_nonneg (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (hy : inside y) (v : Coord n) : 0 ≤ turns b t x y v :=
  mul_nonneg (mul_nonneg (by positivity)
    (transition_pos hn _ hx.simplex hy.simplex ht).le) ((density_law hn hx hy ht hb).2.2 _)

theorem turns_zero (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (hy : inside y) : 0 < turns b t x y 0 := by
  rw [turns,show radians (0 : Coord n) = 0 by simp [radians]]
  exact mul_pos (mul_pos (by positivity) (transition_pos hn _ hx.simplex hy.simplex ht))
    (at_zero hn hx hy ht hb)

theorem radians_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : State n → E) :
    ∫ v : Coord n, f (radians v) = ((2*π)^n)⁻¹ • ∫ w, f w := by
  have he := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm.integral_comp'
    (fun z : State n => f ((2*π : ℝ) • z))
  change (∫ v : Coord n, f (radians v)) = ∫ z : State n, f ((2*π : ℝ) • z) at he
  rw [he,Measure.integral_comp_smul_of_nonneg _ f _ (hR := by positivity)]
  simp

theorem law_zero {μ : Measure (Coord n)} (ref : Reference μ) (hn : 0 < n) (f : Coord n → ℝ) :
    ∫ z, f z ∂law 0 μ = (normConst (params (0 : Coord n)))⁻¹ * ∫ z, f z ∂μ := by
  rw [law,integral_withDensity_eq_integral_toReal_smul (weight_meas 0).ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ref.support] with z hz
  rw [ENNReal.toReal_ofReal (weight_pos 0 hn hz).le,smul_eq_mul,weight]
  simp [mon,params]

theorem turns_semigroup {μ : Measure (Coord n)} [IsFiniteMeasure μ] (ref : Reference μ)
    (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hs : 0 < s) (hx : inside x) (hy : inside y)
    (v : Coord n) :
    ∫ z, ∫ w, turns b t x z w * turns b s z y (v-w) ∂volume ∂law 0 μ =
      turns b (t+s) x y v := by
  have hn' : 0 < n := by omega
  let c := (2*π)^n * normConst (params (0 : Coord n))
  have he (z w : Coord n) : turns b t x z w * turns b s z y (v-w) =
      c^2 * (lift b t x z (radians w) * lift b s z y (radians v - radians w)) := by
    rw [turns_eq hn',turns_eq hn',show radians (v-w) = radians v - radians w by simp [radians,smul_sub]]
    unfold c
    ring
  have H (z : Coord n) := radians_integral
    (fun a => lift b t x z a * lift b s z y (radians v-a))
  rw [law_zero ref hn',turns_eq hn']
  simp_rw [he,integral_const_mul,H,smul_eq_mul,integral_const_mul,
    lifted_semigroup ref hn hb ht hs hx hy]
  unfold c
  have := base_pos (0 : Coord n) hn'
  field_simp

theorem turns_mass (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (hy : inside y) :
    ∫ v, turns b t x y v = transition 0 x y t := by
  obtain ⟨hp,_,hg⟩ := density_law hn hx hy ht hb
  have hc : Continuous (pdf b t x y) := Inversion.inverse_cont (integrable hn hx hy ht hb)
  have he : ∫ w, pdf b t x y w = 1 := by
    have H : ∫ _w, (1:ℝ) ∂measure b t x y = 1 := by simp
    rw [measure,integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at H
    simpa only [ENNReal.toReal_ofReal (hg _),smul_eq_mul,mul_one] using H
  unfold turns
  rw [integral_const_mul,radians_integral,he,smul_eq_mul]
  field_simp

theorem turns_char (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (hy : inside y) (u : State n) :
    ∫ v, (turns b t x y v : ℂ) * Complex.exp (↑(inner ℝ (radians v) u) * Complex.I) =
      ↑(transition 0 x y t) * phi b t x y u := by
  obtain ⟨_,he,hg⟩ := density_law hn hx hy ht hb
  have hc : Continuous (pdf b t x y) := Inversion.inverse_cont (integrable hn hx hy ht hb)
  rw [← he,charFun_apply,measure,integral_withDensity_eq_integral_toReal_smul
    hc.measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hg _),Complex.real_smul]
  let f (z : State n) := (pdf b t x y z : ℂ) * Complex.exp (↑(inner ℝ z u) * Complex.I)
  simp_rw [turns,Complex.ofReal_mul,mul_assoc]
  rw [integral_const_mul,integral_const_mul,radians_integral f,Complex.real_smul]
  push_cast
  have h : (2*(π:ℂ)) ≠ 0 := by exact_mod_cast (show (2*π:ℝ) ≠ 0 by positivity)
  field_simp
  rfl

end FlagAreas.Bridge
