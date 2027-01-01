module

public import FlagAreas.Endpoint.Law
public import Mathlib.Probability.Distributions.Beta

/-! One step of simplex integration by stick breaking. -/

open Filter Topology MeasureTheory Set Real
open FlagAreas.Endpoint

@[expose] public noncomputable section

namespace FlagAreas.Dirichlet

variable {n : ℕ}

open ProbabilityTheory

theorem beta_real (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ x in Ioo (0:ℝ) 1, x ^ (a-1) * (1-x) ^ (b-1)) = beta a b := by
  rw [beta_eq_betaIntegralReal a b ha hb,Complex.betaIntegral,
    intervalIntegral.integral_of_le zero_le_one,← integral_Ioc_eq_integral_Ioo,
    ← RCLike.re_to_complex,← integral_re]
  · refine setIntegral_congr_fun measurableSet_Ioc fun x ⟨hx,hy⟩ => ?_
    norm_cast
    rw [← Complex.ofReal_cpow,← Complex.ofReal_cpow,RCLike.re_to_complex,
      Complex.re_mul_ofReal,Complex.ofReal_re]
    all_goals linarith
  convert Complex.betaIntegral_convergent (u := a) (v := b) (by simpa) (by simpa)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,IntegrableOn]

def segment (n : ℕ) : Measure ℝ :=
  (volume.restrict (Ioo (0:ℝ) 1)).withDensity (fun x => ENNReal.ofReal ((1-x)^n))

instance segment_finite (n : ℕ) : IsFiniteMeasure (segment n) := by
  constructor
  rw [segment,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  apply lt_of_le_of_lt (b := ∫⁻ _ in Ioo (0:ℝ) 1, (1:ENNReal))
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ (sub_nonneg.mpr hx.2.le)
      (sub_le_self _ hx.1.le))
  · simp

theorem segment_mem (n : ℕ) : ∀ᵐ s ∂segment n, s ∈ Ioo (0:ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

theorem segment_integral (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (∫ s, s ^ a * (1-s) ^ b ∂segment n) =
      beta (1+a) ((n:ℝ)+1+b) := by
  rw [segment, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← beta_real _ _ (by positivity) (by positivity)]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have h := sub_pos.mpr hs.2
  rw [ENNReal.toReal_ofReal (pow_nonneg h.le _),smul_eq_mul,add_sub_cancel_left,
    show (n:ℝ)+1+b-1 = n+b by ring,Real.rpow_add h,Real.rpow_natCast]
  ring

end FlagAreas.Dirichlet
