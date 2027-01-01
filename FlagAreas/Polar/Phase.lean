module

public import FlagAreas.Geometry.Curves
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The orthogonal change of basis on the two real drivers of an edge. -/

open Filter Topology Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Polar

variable {a b : ℂ}

def phase (a b : ℂ) := conj b * a / ↑(‖a‖ * ‖b‖)

theorem phase_swap (a b : ℂ) : phase b a = conj (phase a b) := by
  simp [phase,mul_comm]

theorem phase_norm (ha : a ≠ 0) (hb : b ≠ 0) : ‖phase a b‖ = 1 := by
  simp [phase,mul_comm,ha,hb]

theorem phase_sq (ha : a ≠ 0) (hb : b ≠ 0) :
    (phase a b).re ^ 2 + (phase a b).im ^ 2 = 1 := by
  rw [sq,sq,← Complex.normSq_apply,← Complex.sq_norm,phase_norm ha hb,one_pow]

theorem phase_self (ha : a ≠ 0) : phase a a = 1 := by
  rw [phase,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,← sq]
  exact div_self (by simp [ha])

theorem phase_mul (a b : ℂ) : phase a b * ↑(‖a‖ * ‖b‖) = conj b * a := by
  by_cases ha : a = 0
  · simp [ha,phase]
  by_cases hb : b = 0
  · simp [hb,phase]
  exact div_mul_cancel₀ _ (by simp [ha,hb])

theorem phase_ratio (a b : ℂ) : phase a b * ↑(‖a‖ / ‖b‖) = a / b := by
  by_cases ha : a = 0
  · simp [ha,phase]
  by_cases hb : b = 0
  · simp [hb,phase]
  have e : (↑‖b‖ : ℂ)^2 = conj b * b := by
    rw [← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  have h₁ : (↑‖a‖ : ℂ) ≠ 0 := by simp [ha]
  have h₂ : (↑‖b‖ : ℂ) ≠ 0 := by simp [hb]
  unfold phase
  push_cast
  field_simp
  rw [e]


theorem phase_orthogonal (ha : a ≠ 0) (hb : b ≠ 0) (x y : ℝ) :
    (x * (phase a b).re - y * (phase b a).im)^2 +
    (y * (phase b a).re - x * (phase a b).im)^2 = x^2 + y^2 := by
  rw [phase_swap a b,Complex.conj_re,Complex.conj_im]
  calc
    _ = (x^2 + y^2) * ((phase a b).re ^ 2 + (phase a b).im ^ 2) := by ring
    _ = _ := by rw [phase_sq ha hb,mul_one]

theorem phase_smooth {n : ℕ} (r i j : Fin n) (V : Mat n) (hi : V r i ≠ 0) (hj : V r j ≠ 0) :
    ContDiffAt ℝ 2 (fun W : Mat n => phase (W r i) (W r j)) V := by
  have E (l : Fin n) : ContDiffAt ℝ 2 (fun W : Mat n => W r l) V :=
    (Matrix.entryLinearMap ℝ ℂ r l).toContinuousLinearMap.contDiff.contDiffAt
  have H := Complex.ofRealCLM.contDiff.contDiffAt.comp V (((E i).norm ℝ hi).mul ((E j).norm ℝ hj))
  simp only [phase,div_eq_mul_inv]
  exact ((Complex.conjCLE.contDiff.contDiffAt.comp V (E j)).mul (E i)).mul
    (H.inv (by simp [hi,hj]))

end FlagAreas.Polar
