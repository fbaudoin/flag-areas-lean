module

public import FlagAreas.Planar.Path
public import FlagAreas.Lamperti.Normal

/-! A fourth moment estimate for the circular Gaussian. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding combine
open scoped NNReal Matrix.Norms.Operator ComplexConjugate ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Planar

open Lamperti Area
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℝ → Ω → Row n} {z : Row n} {s t T : ℝ} {a x : ℂ} {R : ℝ}


theorem real_fourth (v : ℝ≥0) :
    Integrable (fun x : ℝ => ‖x‖^4) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal' _ (by simp : (↑(4:ℕ) : ENNReal) ≠ ⊤)).integrable_norm_pow
    (p := 4) (by decide)

theorem circular_fourth (v : ℝ≥0) :
    Integrable (fun x : ℂ => ‖x‖^4) (circular v) ∧
    (∫ x, ‖x‖^4 ∂circular v) ≤ 4 * gaussFourth * (v:ℝ)^2 := by
  let μ := gaussianReal 0 v
  let g (x : ℝ × ℝ) := 2 * (‖x.1‖^4 + ‖x.2‖^4)
  have hg : Integrable g (μ.prod μ) :=
    (((real_fourth v).comp_fst μ).add ((real_fourth v).comp_snd μ)).const_mul _
  have hb (x : ℝ × ℝ) : ‖combine x‖^4 ≤ g x := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [combine,Complex.add_re,Complex.add_im,Complex.mul_I_re,Complex.mul_I_im,
      Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero,zero_add,g,Real.norm_eq_abs]
    simp only [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs]
    nlinarith [sq_nonneg (x.1^2-x.2^2)]
  have hi : Integrable (fun x => ‖combine x‖^4) (μ.prod μ) := by
    apply hg.mono' (by unfold combine;fun_prop)
    exact .of_forall fun x => by simpa using hb x
  constructor
  · exact (integrable_map_measure (by fun_prop) combine_cont.measurable.aemeasurable).mpr hi
  rw [circular,integral_map combine_cont.measurable.aemeasurable (by fun_prop)]
  refine (integral_mono hi hg hb).trans ?_
  unfold g
  rw [integral_const_mul,integral_add ((real_fourth v).comp_fst μ) ((real_fourth v).comp_snd μ)]
  rw [integral_fun_fst (fun x : ℝ => ‖x‖^4),integral_fun_snd (fun x : ℝ => ‖x‖^4),
    probReal_univ,one_smul]
  rw [gaussian_fourth]
  linarith

end FlagAreas.Planar
