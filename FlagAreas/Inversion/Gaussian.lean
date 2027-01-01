module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! Gaussian approximation of a probability measure by Fourier integrals. -/

open Filter Topology MeasureTheory Complex Real Module
open scoped FourierTransform RealInnerProductSpace

@[expose] public noncomputable section

namespace FlagAreas.Inversion

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] {μ : Measure V}
    {c : ℝ}

def scale (u : V) := (-(2 * π) : ℝ) • u

def wave (x u : V) := cexp (2 * π * I * ↑⟪x,u⟫)

def heat (c : ℝ) (x : V) : ℝ :=
  (π*c) ^ (finrank ℝ V / 2 : ℝ) * Real.exp (-(π^2 * c) * ‖x‖^2)

def cutoff (c : ℝ) (u : V) := cexp (-↑c⁻¹ * (↑‖u‖ : ℂ)^2)

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem wave_norm (x u : V) : ‖wave x u‖ = 1 := by
  simp [wave,Complex.norm_exp]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem heat_nonneg (hc : 0 < c) (x : V) : 0 ≤ heat c x := by unfold heat; positivity

theorem heat_mass (hc : 0 < c) : (∫ x : V, heat c x) = 1 := by
  unfold heat
  rw [integral_const_mul,GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  have := Real.pi_pos
  rw [show π * c * (π / (π^2 * c)) = 1 by field_simp,Real.one_rpow]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem heat_complex (hc : 0 < c) (x : V) :
    (heat c x : ℂ) = (π*c : ℂ) ^ (finrank ℝ V / 2 : ℂ) *
      cexp (-π^2 * c * ‖x‖^2) := by
  rw [heat,Complex.ofReal_mul,Complex.ofReal_cpow (by positivity),Complex.ofReal_exp]
  push_cast
  ring_nf

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem scaled_char (μ : Measure V) (u : V) :
    charFun μ (scale u) = VectorFourier.fourierIntegral fourierChar μ (innerₗ V).flip 1 u := by
  rw [charFun_eq_fourierIntegral',scale,smul_smul,neg_mul_neg,
    inv_mul_cancel₀ (by positivity),one_smul]
  have H : (innerₗ V).flip = innerₗ V := by
    ext x y
    exact real_inner_comm _ _
  rw [H]

variable [IsProbabilityMeasure μ]

set_option backward.isDefEq.respectTransparency false in
theorem heat_integral (hc : 0 < c) (x : V) :
    (∫ y, (heat c (x-y) : ℂ) ∂μ) =
      ∫ u, cutoff c u * (wave x u * charFun μ (scale u)) := by
  let f (u : V) := cexp (-↑c⁻¹ * (↑‖u‖ : ℂ)^2 + 2 * π * I * ↑⟪x,u⟫)
  have hi : Integrable f := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa) _ _
  have E (y : V) : (heat c (x-y) : ℂ) = 𝓕 f y := by
    rw [heat_complex hc]
    unfold f
    rw [fourier_gaussian_innerProductSpace' (by simpa)]
    congr 1
    · simp
    · simp; congr 1; ring
  simp_rw [E,scaled_char]
  have hg : Integrable (1 : V → ℂ) μ := integrable_const _
  have H := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
    Real.continuous_fourierChar continuous_inner hi hg
  simpa only [smul_eq_mul,Pi.one_apply,mul_one,f,Complex.exp_add,mul_assoc,cutoff,wave]
    using! H

end FlagAreas.Inversion
