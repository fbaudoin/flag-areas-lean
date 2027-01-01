module

public import FlagAreas.Lamperti.Increment

/-! The Fourier symbol of a product of circular Gaussians. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry FlagAreas.Clock
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Lamperti

open FlagAreas.Euclidean
open scoped ComplexConjugate

variable {n : ℕ} {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {B : ℝ≥0 → Γ → ℝ}
    {r t s a : ℝ} {z : Row n} {G : Ω → Pinned.Path n}

def combine (p : ℝ × ℝ) : ℂ := ↑p.1 + ↑p.2 * Complex.I

theorem combine_cont : Continuous combine := by unfold combine;fun_prop

/-- Each component has variance v. -/
def circular (v : ℝ≥0) : Measure ℂ :=
  ((gaussianReal 0 v).prod (gaussianReal 0 v)).map combine

instance (v : ℝ≥0) : IsProbabilityMeasure (circular v) :=
  (Measure.isProbabilityMeasure_map_iff combine_cont.measurable.aemeasurable).mpr inferInstance

def normal (n : ℕ) (v : ℝ≥0) : Measure (Row n) :=
  Measure.pi (fun _ => circular v)

instance (n : ℕ) (v : ℝ≥0) : IsProbabilityMeasure (normal n v) := by
  unfold normal
  infer_instance

theorem circular_char (v : ℝ≥0) (K : StrongDual ℝ ℂ) :
    charFunDual (circular v) K =
      Complex.exp (-((K 1:ℂ)^2 + (K Complex.I:ℂ)^2) / 2 * ↑(v:ℝ)) := by
  have he (p : ℝ × ℝ) : K (combine p) = K 1 * p.1 + K Complex.I * p.2 := by
    have H : combine p = p.1 • (1:ℂ) + p.2 • Complex.I := by simp [combine,Complex.real_smul]
    rw [H,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm p.1,mul_comm p.2]
  rw [charFunDual_apply,circular,integral_map combine_cont.measurable.aemeasurable
    (by fun_prop)]
  have H (a : ℝ) : ∫ x, Complex.exp (↑(a*x) * Complex.I) ∂gaussianReal 0 v =
      Complex.exp (-(↑(v:ℝ) * (a:ℂ)^2 / 2)) := by
    simpa only [charFun_apply,Real.inner_apply,mul_comm a,Complex.ofReal_zero,mul_zero,
      zero_mul,zero_sub] using charFun_gaussianReal (μ := 0) (v := v) a
  simp_rw [he,Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp (↑(K 1*x) * Complex.I))
    (fun x : ℝ => Complex.exp (↑(K Complex.I*x) * Complex.I)),H,H,← Complex.exp_add]
  congr 1
  ring

theorem dual_wave (K : StrongDual ℝ (Row n)) (x : Row n) :
    wave (K.extendRCLike (𝕜 := ℂ)) x = Complex.exp (↑(K x) * Complex.I) := by
  have hr : (K.extendRCLike (𝕜 := ℂ) x).re = K x := StrongDual.re_extendRCLike_apply (𝕜 := ℂ) K x
  rw [wave,argF,Complex.add_conj,hr]
  congr 1
  push_cast
  ring

theorem normal_char (v : ℝ≥0) (K : StrongDual ℝ (Row n)) :
    charFunDual (normal n v) K =
      Complex.exp (symbol (K.extendRCLike (𝕜 := ℂ)) * ↑(v:ℝ)) := by
  let L : Form n := K.extendRCLike
  have he (x : Row n) :
      (K x:ℂ)^2 + (K (Complex.I • x):ℂ)^2 = L x * conj (L x) := by
    have h₁ : (L x).re = K x := StrongDual.re_extendRCLike_apply (𝕜 := ℂ) K x
    have h₂ : (L (Complex.I • x)).re = K (Complex.I • x) :=
      StrongDual.re_extendRCLike_apply (𝕜 := ℂ) K _
    rw [← h₁,← h₂,map_smul,smul_eq_mul]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,pow_two];ring
  rw [normal,charFunDual_pi,symbol,lengthSq,Finset.sum_div,← Finset.sum_neg_distrib,Finset.sum_mul,
    Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [circular_char]
  have hi : Pi.single i Complex.I = Complex.I • (Pi.single i (1:ℂ) : Row n) := by
    funext j
    by_cases h : j = i <;> simp [h]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.single_apply,hi,he,neg_div,L]

end FlagAreas.Lamperti
