module

public import FlagAreas.Euclidean.Skew

/-! Conditional powers of the geometric Brownian radius. -/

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

def rate (a : ℝ) (d : ℕ) := d*a + (d:ℝ)^2/2

def power (B : ℝ≥0 → Γ → ℝ) (r a : ℝ) (d : ℕ) (s : ℝ) (y : Γ) : ℂ :=
  ↑(radius B r a s y ^ d)

omit k in
theorem power_eq (B : ℝ≥0 → Γ → ℝ) (r a : ℝ) (d : ℕ) (s : ℝ) (y : Γ) :
    radius B r a s y ^ d = exp (d*(log r + a*s)) * exp (d*B s.toNNReal y) := by
  rw [radius,← Real.exp_natCast_mul,← exp_add]
  congr 1
  ring

variable (h : Driver Q B)
include h

theorem radius_int (r a : ℝ) (d : ℕ) (s : ℝ) :
    Integrable (fun y => radius B r a s y ^ d) Q := by
  have H := h.brownian.hasLaw_eval s.toNNReal
  have hi : Integrable (fun x : ℝ => exp (d*x)) (gaussianReal 0 s.toNNReal) :=
    integrable_exp_mul_gaussianReal _
  rw [← H.map_eq] at hi
  simp_rw [power_eq]
  exact ((integrable_map_measure (by fun_prop) H.aemeasurable).mp hi).const_mul _

theorem power_int (r a : ℝ) (d : ℕ) (s : ℝ) : Integrable (power B r a d s) Q :=
  (radius_int h r a d s).ofReal

theorem radius_mean (r a : ℝ) (d : ℕ) (hs : 0 ≤ s) :
    ∫ y, radius B r a s y ^ d ∂Q = exp (d*log r + rate a d * s) := by
  have H := mgf_gaussianReal (h.brownian.hasLaw_eval s.toNNReal) d
  rw [Real.coe_toNNReal _ hs] at H
  simp_rw [power_eq,integral_const_mul]
  rw [show (∫ y, exp (d*B s.toNNReal y) ∂Q) = _ from H,← exp_add]
  unfold rate
  congr 1
  ring

theorem conditional_radius (r a : ℝ) (d : ℕ) (hs : 0 ≤ s) (ht : s ≤ t)
    {A : Set Γ} (ha : MeasurableSet[past B s.toNNReal] A) :
    (∫ y in A, radius B r a t y ^ d ∂Q) =
      exp (rate a d * (t-s)) * ∫ y in A, radius B r a s y ^ d ∂Q := by
  let u := s.toNNReal
  let v := t.toNNReal
  have huv : u ≤ v := Real.toNNReal_mono ht
  obtain ⟨E,he,rfl⟩ := ha
  let g (z : Iic u → ℝ) := E.indicator (fun z => exp (d*z ⟨u,le_rfl⟩)) z
  have mg : Measurable g := (continuous_exp.measurable.comp
    (measurable_const.mul (measurable_pi_apply _))).indicator he
  have hi := (h.brownian.indepFun_shift u).comp
    (show Measurable (fun z : ℝ≥0 → ℝ => exp ((d:ℝ)*z (v-u))) by fun_prop) mg
  change IndepFun (fun y => exp (d * (B (u+(v-u)) y - B u y))) (g ∘ record B u) Q at hi
  rw [add_tsub_cancel_of_le huv] at hi
  have H := hi.integral_mul_eq_mul_integral
    (continuous_exp.measurable.comp (measurable_const.mul
      ((h.obs v).sub (h.obs u)))).aestronglyMeasurable
    (mg.comp (record_meas h.obs u)).aestronglyMeasurable
  have H' := mgf_gaussianReal (h.brownian.hasLaw_sub v u) d
  erw [coe_nnDist,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (u:ℝ) ≤ v from huv))] at H'
  change _ = mgf (fun y => B v y - B u y) Q d * _ at H
  erw [H'] at H
  have he' : (u:ℝ) = s := Real.coe_toNNReal _ hs
  have he'' : (v:ℝ) = t := Real.coe_toNNReal _ (hs.trans ht)
  rw [he',he''] at H
  have e : (∫ y in record B u ⁻¹' E, exp (d*B v y) ∂Q) =
      exp (0*d+(t-s)*(d:ℝ)^2/2) * ∫ y in record B u ⁻¹' E, exp (d*B u y) ∂Q := by
    rw [← integral_indicator (record_meas h.obs u he),← integral_indicator (record_meas h.obs u he)]
    refine Eq.trans ?_ H
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : record B u y ∈ E
    · simp only [Pi.mul_apply,Function.comp_apply,g,indicator_of_mem hy,
        indicator_of_mem (show y ∈ record B u ⁻¹' E from hy),← exp_add]
      congr 1
      change _ = _ + (d:ℝ)*B u y
      ring
    · simp [g,hy]
  simp_rw [power_eq,integral_const_mul]
  rw [e,← mul_assoc,← mul_assoc,← exp_add,← exp_add]
  unfold rate
  congr 2
  ring

end FlagAreas.Lamperti
