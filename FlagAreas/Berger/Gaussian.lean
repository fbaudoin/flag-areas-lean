module

public import FlagAreas.Berger.Law
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.Integration

/-! Conditional Fourier factors for a Brownian rotation. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Berger

variable {n : ℕ}


open ProbabilityTheory

def wave (u x : ℝ) : ℂ := cexp (↑(x*u) * I)

@[simp] theorem wave_norm (u x : ℝ) : ‖wave u x‖ = 1 := by exact Complex.norm_exp_ofReal_mul_I _

@[fun_prop] theorem wave_cont (u : ℝ) : Continuous (wave u) := by unfold wave; fun_prop

theorem wave_add (u x y : ℝ) : wave u (x+y) = wave u x * wave u y := by
  simp [wave,add_mul,Complex.exp_add]

variable {Γ : Type*} [m : MeasurableSpace Γ] {Q : Measure Γ} {B : ℝ≥0 → Γ → ℝ}

def record (B : ℝ≥0 → Γ → ℝ) (s : ℝ≥0) (y : Γ) (r : Iic s) := B r y

abbrev past (B : ℝ≥0 → Γ → ℝ) (s : ℝ≥0) :=
  MeasurableSpace.comap (record B s) inferInstance

theorem record_meas (h : ∀ t, Measurable (B t)) (s : ℝ≥0) :
    Measurable (record B s) := Measurable.of_eval fun t => h t

theorem past_le (h : ∀ t, Measurable (B t)) (s : ℝ≥0) : past B s ≤ m :=
  (record_meas h s).comap_le

omit m in
theorem past_mono (B : ℝ≥0 → Γ → ℝ) : Monotone (past B) := by
  intro s t h
  let f (z : Iic t → ℝ) (r : Iic s) := z ⟨r, r.property.trans h⟩
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  rintro A ⟨E,he,rfl⟩
  exact ⟨f ⁻¹' E,hf he,rfl⟩

omit m in
theorem past_obs (B : ℝ≥0 → Γ → ℝ) (s : ℝ≥0) : Measurable[past B s] (B s) :=
  fun _ he => ⟨_,measurable_pi_apply (⟨s,le_rfl⟩ : Iic s) he,rfl⟩

def damp (s u t : ℝ) : ℂ := ↑(Real.exp (-(u^2/2)*(t-s)))

theorem damp_deriv (s u t : ℝ) :
    HasDerivAt (damp s u) (-((u:ℂ)^2/2)*damp s u t) t := by
  convert (((hasDerivAt_id' t).sub_const s).const_mul (-(u^2/2))).exp.ofReal_comp using 1
  · rfl
  unfold damp
  push_cast
  ring

theorem gaussian_wave (h : IsPreBrownianReal B Q) (s t : ℝ≥0) (hst : s ≤ t) (u : ℝ) :
    (∫ y, wave u (B t y - B s y) ∂Q) = damp s u t := by
  have H := (h.hasLaw_sub t s).integral_comp (wave_cont u).measurable.aestronglyMeasurable
  refine H.trans ?_
  have e := charFun_gaussianReal (μ := 0) (v := nnDist (t:ℝ) s) u
  rw [charFun_apply,coe_nnDist,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ) ≤ t from hst))] at e
  simp only [Real.inner_apply,ofReal_zero,mul_zero,zero_mul,zero_sub] at e
  unfold wave damp
  erw [e,Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem conditional_wave (h : IsPreBrownianReal B Q) (hm : ∀ t, Measurable (B t))
    (s t : ℝ≥0) (hst : s ≤ t) (u : ℝ) {A : Set Γ} (ha : MeasurableSet[past B s] A) :
    (∫ y in A, wave u (B t y) ∂Q) = damp s u t * ∫ y in A, wave u (B s y) ∂Q := by
  obtain ⟨E,he,rfl⟩ := ha
  let g (z : Iic s → ℝ) := E.indicator (fun z => wave u (z ⟨s,le_rfl⟩)) z
  have mg : Measurable g :=
    ((wave_cont u).measurable.comp (measurable_pi_apply _)).indicator he
  have hi := (h.indepFun_shift s).comp
    ((wave_cont u).measurable.comp (measurable_pi_apply (t-s))) mg
  change IndepFun (fun y => wave u (B (s+(t-s)) y - B s y)) (g ∘ record B s) Q at hi
  rw [add_tsub_cancel_of_le hst] at hi
  have H := IndepFun.integral_mul_eq_mul_integral hi
    ((wave_cont u).measurable.comp ((hm t).sub (hm s))).aestronglyMeasurable
    (mg.comp (record_meas hm s)).aestronglyMeasurable
  rw [gaussian_wave h s t hst u] at H
  rw [← integral_indicator (record_meas hm s he), ← integral_indicator (record_meas hm s he)]
  convert H using 1
  · apply integral_congr_ae
    filter_upwards with y
    by_cases hy : record B s y ∈ E
    · simp only [Pi.mul_apply,Function.comp_apply,g,indicator_of_mem hy,
        indicator_of_mem (show y ∈ record B s ⁻¹' E from hy)]
      change _ = _ * wave u (B s y)
      rw [← wave_add,sub_add_cancel]
    · simp [g,hy]
  · rfl

end FlagAreas.Berger
