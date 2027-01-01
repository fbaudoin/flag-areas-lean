module

public import FlagAreas.Polar.Edges

/-! Rotating back gives exactly the mass and argument derivatives. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Polar

open Driver Rotate

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {r : Fin n} {φ : Mat n → ℝ} {K : Coefficients n} {δ : ℝ}



variable {F : Family n} {d : Rates n} {Y : Noise n Ω}

variable (r k : Fin n)

theorem phase_real (a b : ℂ) :
    (conj b * a).re = (phase a b).re * (‖a‖ * ‖b‖) := by
  rw [← phase_mul,Complex.mul_re]; simp

theorem phase_imag (a b : ℂ) :
    (conj b * (a * Complex.I)).re = -(phase a b).im * (‖a‖ * ‖b‖) := by
  rw [← mul_assoc,← phase_mul,Complex.mul_I_re,Complex.mul_im]; simp

theorem phase_real_div (a b : ℂ) :
    (a * Complex.I / b).im = (phase a b).re * (‖a‖ / ‖b‖) := by
  rw [mul_div_right_comm,← phase_ratio,Complex.mul_I_im,Complex.mul_re]; simp

theorem phase_imag_div (a b : ℂ) :
    (a / b).im = (phase a b).im * (‖a‖ / ‖b‖) := by
  rw [← phase_ratio,Complex.mul_im]; simp

theorem pull_radial (V : Frame n) (hv : InChart V r) (i j : Fin n) :
    pull (twist r) (radial r k) i j V = massField r k i j V := by
  rw [pull,twist_apply hv]
  simp only [Rotate.row,radial_eq,massField]
  rcases lt_trichotomy i j with h|rfl|h
  · rw [upper k _ h]
    by_cases hj : j = k
    · subst k
      simp only [h,h.not_gt,h.ne,ite_true,ite_false,add_zero,sub_zero,phase_real]
      ring
    by_cases hi : i = k
    · subst k
      simp only [h,h.not_gt,h.ne.symm,ite_true,ite_false,zero_add,zero_sub,mul_neg,
        Complex.neg_re,phase_real,phase_swap (V r i) (V r j),Complex.conj_re]
      ring
    simp [hj,hi]
  · rw [noise_diagonal]
    by_cases hi : i = k
    · subst k
      simp [← mul_assoc,← Complex.normSq_eq_conj_mul_self]
    simp [hi]
  · rw [lower k _ h]
    by_cases hj : j = k
    · subst k
      simp only [h,h.not_gt,h.ne.symm,ite_true,ite_false,add_zero,zero_add,phase_imag,
        phase_swap (V r j) (V r i),Complex.conj_im]
      ring
    by_cases hi : i = k
    · subst k
      simp only [h,h.not_gt,h.ne,ite_true,ite_false,zero_add,add_zero,phase_imag]
      ring
    simp [hi,hj]

theorem pull_angular (V : Frame n) (hv : InChart V r) (i j : Fin n) :
    pull (twist r) (angular r k) i j V = angleField r k i j V := by
  rw [pull,twist_apply hv]
  simp only [Rotate.row,angular_eq,angleField]
  rcases lt_trichotomy i j with h|rfl|h
  · rw [upper k _ h]
    by_cases hj : j = k
    · subst k
      simp only [h,h.not_gt,h.ne,h.ne.symm,ite_true,ite_false,add_zero,sub_zero,
        false_and,phase_imag_div,phase_swap (V r i) (V r j),Complex.conj_im]
      ring
    by_cases hi : i = k
    · subst k
      simp only [h,h.not_gt,h.ne,h.ne.symm,ite_true,ite_false,zero_add,zero_sub,neg_div,
        Complex.neg_im,false_and,phase_imag_div]
      ring
    simp [hj,hi]
  · rw [noise_diagonal]
    by_cases hi : i = k
    · subst k
      simp [phase_self (hv i),mul_div_cancel_left₀ _ (hv i)]
    simp [hi]
  · rw [lower k _ h]
    by_cases hj : j = k
    · subst k
      simp only [h,h.not_gt,h.ne,h.ne.symm,ite_true,ite_false,add_zero,zero_add,
        false_and,phase_real_div,phase_swap (V r j) (V r i),Complex.conj_re]
      ring
    by_cases hi : i = k
    · subst k
      simp only [h,h.not_gt,h.ne,h.ne.symm,ite_true,ite_false,zero_add,add_zero,
        false_and,phase_real_div,phase_swap (V r j) (V r i),Complex.conj_re]
      ring
    simp [hi,hj]

end FlagAreas.Polar
