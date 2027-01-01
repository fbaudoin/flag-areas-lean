module

public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Fourier inversion for the centered Cauchy law in mathlib's probability convention. -/

open MeasureTheory ProbabilityTheory Set Complex
open scoped FourierTransform Real NNReal

public section

namespace FlagAreas

/-- Our Fourier variable is in cycles, while the characteristic function
uses radians. -/
private noncomputable def kernel (a t : ℝ) : ℂ :=
  Real.exp (-2 * π * a * |t|)

private lemma fourier_kernel {γ : ℝ≥0} (hγ : γ ≠ 0) (x : ℝ) :
    𝓕 (kernel γ) x = (cauchyPDFReal 0 γ x : ℂ) := by
  let A : ℂ := 2 * π * (γ : ℝ) - 2 * π * x * I
  let B : ℂ := -2 * π * (γ : ℝ) - 2 * π * x * I
  have ha : 0 < A.re := by simp [A]; positivity
  have hb : B.re < 0 := by
    simp [B, neg_mul]
    positivity
  let g (t : ℝ) := cexp (↑(-2 * π * t * x : ℝ) * I) • kernel γ t
  have left : EqOn g (fun t : ℝ => cexp (A * t)) (Iic 0) := by
    intro t ht
    simp only [g, kernel, abs_of_nonpos (mem_Iic.mp ht), smul_eq_mul, ofReal_exp,
      ← Complex.exp_add, A]
    push_cast
    congr 1
    ring
  have right : EqOn g (fun t : ℝ => cexp (B * t)) (Ioi 0) := by
    intro t ht
    simp only [g, kernel, abs_of_pos (mem_Ioi.mp ht), smul_eq_mul, ofReal_exp,
      ← Complex.exp_add, B]
    push_cast
    congr 1
    ring
  have hi : Integrable g := by
    have hl := (integrableOn_exp_mul_complex_Iic ha 0).congr_fun left.symm measurableSet_Iic
    have hr := (integrableOn_exp_mul_complex_Ioi hb 0).congr_fun right.symm measurableSet_Ioi
    simpa using hl.union hr
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_add_compl measurableSet_Iic hi,
    compl_Iic, setIntegral_congr_fun measurableSet_Iic left,
    setIntegral_congr_fun measurableSet_Ioi right, integral_exp_mul_complex_Iic ha,
    integral_exp_mul_complex_Ioi hb]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, cauchyPDFReal_def, sub_zero]
  have hA : A ≠ 0 := fun h => ha.ne (by rw [h]; rfl)
  have hB : B ≠ 0 := fun h => hb.ne (by rw [h]; rfl)
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd : (x : ℂ) ^ 2 + ((γ : ℝ) : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show x ^ 2 + (γ : ℝ) ^ 2 ≠ 0 by positivity)
  push_cast
  field_simp
  unfold A B
  ring_nf
  simp [I_sq]

private lemma integrable_kernel {γ : ℝ≥0} (hγ : γ ≠ 0) : Integrable (kernel γ) := by
  apply Integrable.of_integral_ne_zero
  have h := fourier_kernel hγ 0
  rw [Real.fourier_real_eq_integral_exp_smul] at h
  simp only [mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at h
  rw [h]
  exact ofReal_ne_zero.mpr (cauchyPDF_pos 0 hγ 0).ne'

/-- The characteristic function of the centered Cauchy probability measure.
At scale zero mathlib uses the point mass at zero. -/
theorem charFun_cauchy_zero (γ : ℝ≥0) (s : ℝ) :
    charFun (cauchyMeasure 0 γ) s = (Real.exp (-(γ : ℝ) * |s|) : ℂ) := by
  by_cases hγ : γ = 0
  · simp [hγ]
  have hF : 𝓕 (kernel γ) = fun x => (cauchyPDFReal 0 γ x : ℂ) := funext (fourier_kernel hγ)
  have hi : Integrable (𝓕 (kernel γ)) := by
    rw [hF]
    exact (integrable_cauchyPDFReal 0).ofReal
  have hc : Continuous (kernel γ) := by unfold kernel; fun_prop
  have inv := (integrable_kernel hγ).fourierInv_fourier_eq hi
    (hc.continuousAt (x := s / (2 * π)))
  rw [hF, Real.fourierInv_eq'] at inv
  have scale : -2 * π * (γ : ℝ) * |s / (2 * π)| = -(γ : ℝ) * |s| := by
    rw [abs_div, abs_of_pos (show 0 < 2 * π by positivity)]
    field_simp
  unfold kernel at inv
  rw [scale] at inv
  rw [charFun_apply_real, cauchyMeasure_of_scale_ne_zero 0 hγ,
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF _ _)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top), ← inv]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have arg : 2 * π * inner ℝ x (s / (2 * π)) = s * x := by
    rw [Real.inner_apply]
    field_simp
  dsimp only
  rw [arg, ofReal_mul, cauchyPDF_def, ENNReal.toReal_ofReal (cauchyPDF_pos 0 hγ x).le,
    Complex.real_smul, smul_eq_mul, mul_comm]

end FlagAreas
