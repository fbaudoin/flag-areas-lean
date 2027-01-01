module

public import FlagAreas.Period.Uniqueness

/-! A continuous representative of the wrapped density. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Period

variable {n : ℕ} {x y : Coord n} {b t : ℝ}

theorem char_norm (k : WindingIndex n) (u : Torus n) : ‖mFourier k u‖ = 1 := by
  simp only [mFourier,AddCircle.fourier_apply,ContinuousMap.coe_mk,norm_prod,
    Circle.norm_coe,Finset.prod_const_one]

theorem orthogonal (k j : WindingIndex n) :
    ∫ u : Torus n, mFourier (-k) u * mFourier j u = if k = j then 1 else 0 := by
  have H := orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin n)) k j
  simp only [mFourierLp,ContinuousMap.inner_toLp] at H
  simp_rw [mFourier_neg,mul_comm _ (mFourier j _)]
  exact H

def series (c : WindingIndex n → ℂ) (u : Torus n) :=
  ∑' k, c k * mFourier (-k) u

theorem series_cont {c : WindingIndex n → ℂ} (hc : Summable c) : Continuous (series c) :=
  continuous_tsum (fun _ => continuous_const.mul (mFourier _).continuous)
    hc.norm (fun k u => by simp [char_norm])

theorem series_coeff {c : WindingIndex n → ℂ} (hc : Summable c) (j : WindingIndex n) :
    ∫ u, series c u * mFourier j u = c j := by
  let F (k : WindingIndex n) (u : Torus n) := c k * mFourier (-k) u * mFourier j u
  have he (k : WindingIndex n) : ∫ u, ‖F k u‖ = ‖c k‖ := by
    simp [F,char_norm]
  have hi (k : WindingIndex n) : Integrable (F k) :=
    (show Continuous (F k) by unfold F;fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have H := integral_tsum_of_summable_integral_norm hi (by simp_rw [he];exact hc.norm)
  simp_rw [series,← tsum_mul_right]
  rw [← H]
  simp only [F,mul_assoc,integral_const_mul,orthogonal]
  simp [mul_ite]

def coefficient (b t : ℝ) (x y : Coord n) (k : WindingIndex n) :=
  (transition 0 x y t : ℂ) * phi b t x y (frequency k)

def wrapped (b t : ℝ) (x y : Coord n) := series (coefficient b t x y)

theorem coeff_sum (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (hy : inside y) : Summable (coefficient b t x y) :=
  (phi_sum hn hb ht hx hy).mul_left _

theorem wrapped_cont (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (hy : inside y) : Continuous (wrapped b t x y) :=
  series_cont (coeff_sum hn hb ht hx hy)

theorem wrapped_ae (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (hy : inside y) :
    ∀ᵐ u : Torus n, (↑(fold (turns b t x y) u) : ℂ) = wrapped b t x y u := by
  have hc := turns_cont hn hb ht hx hy
  have hi := turns_int hn hb ht hx hy
  have hp : 0 < ∫ v, turns b t x y v := by
    rw [turns_mass hn hb ht hx hy]
    exact transition_pos hn _ hx.simplex hy.simplex ht
  have h := (wrapped_cont hn hb ht hx hy).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  refine unique (fold_int hc hi hp).ofReal h fun k => ?_
  rw [fold_test hc hi,wrapped,series_coeff (coeff_sum hn hb ht hx hy)]
  simp_rw [character]
  exact turns_char hn hb ht hx hy _

end FlagAreas.Period
