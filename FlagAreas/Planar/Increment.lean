module

public import FlagAreas.Planar.Reflection
public import FlagAreas.Planar.Fourth
public import FlagAreas.Lamperti.Spitzer

/-! Estimates on the error contributed by one planar increment. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Planar

open Lamperti Area
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℝ → Ω → Row n} {z : Row n} {s t T : ℝ} {a x : ℂ} {R : ℝ}

def step (R : ℝ) (Z : ℝ → Ω → Row n) (i : Fin n) (s t : ℝ) (ω : Ω) :=
  correction R (Z s ω i) (Z t ω i - Z s ω i)

theorem bound (R : ℝ) (x d : ℂ) : ‖correction R x d‖ ≤ 1 := by
  let u := d * scale R x
  rw [Real.norm_eq_abs]
  by_cases h : ‖u‖ ≤ 1/2
  · exact (err_bound u).trans (by nlinarith [norm_nonneg u])
  change |err u| ≤ 1
  rw [err,ite_eq_right h];simp

theorem correction_meas (R : ℝ) : Measurable (Function.uncurry (correction R)) :=
  err_meas.comp (measurable_snd.mul ((scale_meas R).comp measurable_fst))

theorem step_meas (p : Brownian P Z z) (i : Fin n) (hs : 0 ≤ s) (ht : s ≤ t) (R : ℝ) :
    Measurable (step R Z i s t) := by
  have H := (measurable_pi_apply i).comp (p.obs s hs)
  exact (correction_meas R).comp (H.prodMk
    (((measurable_pi_apply i).comp (p.obs t (hs.trans ht))).sub H))

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem increment_law (p : Brownian P Z z) (i : Fin n) (hs : 0 ≤ s) (ht : s ≤ t) :
    P.map (fun ω => Z t ω i - Z s ω i) = circular (t-s).toNNReal := by
  have H := p.law hs ht
  have G := measurePreserving_eval (fun _ : Fin n => circular (t-s).toNNReal) i
  exact (G.hasLaw.comp H).map_eq

theorem step_integrable (p : Brownian P Z z) (i : Fin n) (hs : 0 ≤ s) (ht : s ≤ t) (R : ℝ) :
    Integrable (fun ω => step R Z i s t ω ^ 2) P := by
  refine (integrable_const (1:ℝ)).mono' (by have := step_meas p i hs ht R;fun_prop) ?_
  filter_upwards with ω
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (bound R _ _)

theorem second (p : Brownian P Z z) (i : Fin n) (hs : 0 ≤ s) (ht : s ≤ t) (hR : 0 ≤ R) :
    (∫ ω, step R Z i s t ω ^ 2 ∂P) ≤ R^4 * (4 * gaussFourth) * (t-s)^2 := by
  let D (ω : Ω) := Z t ω i - Z s ω i
  have hd : Measurable D := ((measurable_pi_apply i).comp (p.obs t (hs.trans ht))).sub
    ((measurable_pi_apply i).comp (p.obs s hs))
  have hl : P.map D = circular (t-s).toNNReal := increment_law p i hs ht
  obtain ⟨hi,hb⟩ := circular_fourth (t-s).toNNReal
  rw [← hl] at hi hb
  rw [integral_map hd.aemeasurable (by fun_prop),Real.coe_toNNReal _ (sub_nonneg.mpr ht)] at hb
  have H : Integrable (fun ω => ‖D ω‖^4) P :=
    (integrable_map_measure (by fun_prop) hd.aemeasurable).mp hi
  refine (integral_mono (step_integrable p i hs ht R) (H.const_mul (R^4)) ?_).trans ?_
  · intro ω
    change step R Z i s t ω ^ 2 ≤ R ^ 4 * ‖D ω‖ ^ 4
    rw [← sq_abs]
    have h := err_bound (D ω * scale R (Z s ω i))
    rw [norm_mul] at h
    refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
    rw [← pow_mul,mul_pow,show 2*2 = (4:ℕ) by decide,mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (scale_bound hR _) _) (by positivity)
  rw [integral_const_mul,mul_assoc (R^4)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end FlagAreas.Planar
