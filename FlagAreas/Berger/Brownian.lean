module

public import FlagAreas.Berger.RotationLaw
public import FlagAreas.Construction.Modification
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

/-! A real Brownian motion from the consistent Gaussian laws and a continuous version. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Berger

variable {n : ℕ}


open ProbabilityTheory ProbabilityTheory.BrownianReal Construction

abbrev Noise := ℝ≥0 → ℝ

def wiener : Measure Noise :=
  projectiveLimit (α := fun _ : ℝ≥0 => ℝ) projectiveFamily isProjectiveMeasureFamily_projectiveFamily

instance : IsProbabilityMeasure wiener := by unfold wiener; infer_instance

theorem raw_brownian : IsPreBrownianReal (fun t (x : Noise) => x t) wiener := by
  constructor
  intro J
  exact ⟨J.measurable_restrict.aemeasurable,
    isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_projectiveFamily J⟩

def gaussFourth := ∫ x : ℝ, ‖x‖^4 ∂gaussianReal 0 1

theorem gaussian_scale (v : ℝ≥0) :
    (gaussianReal 0 1).map (Real.sqrt v * ·) = gaussianReal 0 v := by
  rw [gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  exact NNReal.eq (Real.sq_sqrt v.val_nonneg)

theorem gaussian_fourth (v : ℝ≥0) :
    (∫ x : ℝ, ‖x‖^4 ∂gaussianReal 0 v) = gaussFourth * (v:ℝ)^2 := by
  rw [← gaussian_scale,integral_map (by fun_prop) (by fun_prop)]
  simp only [norm_mul,mul_pow,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    integral_const_mul]
  have e : Real.sqrt v ^ 4 = (v:ℝ)^2 := by
    erw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt v.val_nonneg]
    rfl
  rw [e,mul_comm]
  rfl

theorem fourth_of_preBrownian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    Fourth P (fun t x => B t.toNNReal x) gaussFourth := by
  constructor
  · exact integral_nonneg fun _ => by positivity
  · exact fun _ _ => hm _
  · intro s t _ _
    have H := h.hasLaw_sub s.toNNReal t.toNNReal
    have hi : Integrable (fun x : ℝ => ‖x‖^4) (gaussianReal 0 (nnDist (s.toNNReal:ℝ) t.toNNReal)) :=
      (memLp_id_gaussianReal' _ (by simp : (↑(4:ℕ) : ENNReal) ≠ ⊤)).integrable_norm_pow
        (p := 4) (by decide)
    erw [← H.map_eq] at hi
    simp only [dist_eq_norm]
    exact (integrable_map_measure (by fun_prop) H.aemeasurable).mp hi
  · intro s t hs ht
    have H := (h.hasLaw_sub s.toNNReal t.toNNReal).integral_comp
      (f := fun x : ℝ => ‖x‖^4) (by fun_prop)
    simp only [dist_eq_norm]
    apply le_of_eq
    refine H.trans ?_
    rw [gaussian_fourth,coe_nnDist]
    have e : dist (s.toNNReal : ℝ) (t.toNNReal : ℝ) = t-s := by
      rw [Real.coe_toNNReal _ hs,Real.coe_toNNReal _ (hs.trans ht),
        Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht),neg_sub]
    exact congrArg (fun r : ℝ => gaussFourth * r^2) e

theorem brownian_fourth : Fourth wiener (fun t x => x t.toNNReal) gaussFourth :=
  fourth_of_preBrownian raw_brownian measurable_pi_apply

theorem brownian_exists : ∃ B : ℝ≥0 → Noise → ℝ, IsBrownianReal B wiener ∧
    (∀ t, Measurable (B t)) ∧ ∀ x, Continuous (fun t => B t x) := by
  obtain ⟨Y,hm,hc,he⟩ := brownian_fourth.modification
  have C (x : Noise) : Continuous (fun t : ℝ≥0 => Y t x) :=
    (hc x).comp_continuous NNReal.continuous_coe fun t => t.val_nonneg
  refine ⟨fun t => Y t,⟨raw_brownian.congr ?_,Eventually.of_forall C⟩,fun t => hm t,C⟩
  intro t
  simpa only [Real.toNNReal_coe] using he t t.val_nonneg

end FlagAreas.Berger
