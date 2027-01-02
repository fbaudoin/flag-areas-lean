module

public import FlagAreas.Planar.Path
public import FlagAreas.Lamperti.Normal

/-! Reflection symmetry cancels the localized winding error at each step. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Planar

open Lamperti Area
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℝ → Ω → Row n} {z : Row n} {s t T : ℝ} {a x : ℂ} {R : ℝ}


theorem circular_reflection (v : ℝ≥0) (a : ℂ) :
    (circular v).map (fun x => conj (x * a)) = (circular v).map (fun x => x * a) := by
  let L : ℂ →L[ℝ] ℂ := a • ContinuousLinearMap.id ℝ ℂ
  let M := Complex.conjCLE.toContinuousLinearMap.comp L
  have he : (fun x => x * a) = L := funext fun x => mul_comm x a
  change (circular v).map (conj ∘ fun x => x * a) = _
  rw [he]
  change (circular v).map M = (circular v).map L
  apply Measure.ext_of_charFunDual
  funext K
  rw [charFunDual_map,charFunDual_map,circular_char,circular_char]
  have hK (x : ℂ) : K x = x.re * K 1 + x.im * K Complex.I := by
    conv_lhs => rw [show x = x.re • (1:ℂ) + x.im • Complex.I by
      simp [Complex.real_smul]]
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have hL (x : ℂ) : L x = a * x := rfl
  have hM (x : ℂ) : M x = conj (a * x) := rfl
  simp only [ContinuousLinearMap.comp_apply,hM,hL,mul_one]
  rw [hK,hK (conj (a * Complex.I)),hK a,hK (a * Complex.I)]
  simp only [Complex.conj_im,Complex.conj_re,Complex.mul_I_re,Complex.mul_I_im]
  push_cast
  ring_nf


theorem centered (v : ℝ≥0) (R : ℝ) (x : ℂ) :
    ∫ d, correction R x d ∂circular v = 0 := by
  let a := scale R x
  have H := congrArg (fun μ : Measure ℂ => ∫ y, err y ∂μ) (circular_reflection v a)
  change (∫ y, err y ∂(circular v).map (fun d => conj (d * a))) =
    ∫ y, err y ∂(circular v).map (fun d => d * a) at H
  rw [integral_map (by fun_prop) err_meas.aestronglyMeasurable,
    integral_map (by fun_prop) err_meas.aestronglyMeasurable] at H
  simp only [odd,integral_neg] at H
  change (∫ d, err (d*a) ∂circular v) = 0
  linarith

end FlagAreas.Planar
