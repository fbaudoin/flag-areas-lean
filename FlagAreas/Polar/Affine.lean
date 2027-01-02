module

public import FlagAreas.Polar.Angular

/-! Affine coefficients in the Brownian basis used for the polar equations. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Polar

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {r : Fin n}
    {s t T : ℝ} {M : Mesh T} [IsProbabilityMeasure P]

open Driver Rotate
variable {Y B : Noise n Ω} {c : Rates n} {D : Directions n} {a : ℝ}


variable (r k j : Fin n) (L : ℂ →L[ℝ] ℝ)

def difference (i : Fin n) (V : Mat n) :=
  (V k i / V r i - V k j / V r j) * ↑(‖V r i‖ / ‖V r j‖)

def pairCoeff (i l : Fin n) (V : Mat n) : ℂ :=
  if i < l then (if l = j then difference r k j i V else 0) -
    (if i = j then difference r k j l V else 0)
  else if l < i then (if i = j then difference r k j l V * Complex.I else 0) +
    (if l = j then difference r k j i V * Complex.I else 0)
  else 0

def affine : Coefficients n := fun i l V => L (pairCoeff r k j i l V)

theorem difference_smooth (i : Fin n) {V : Mat n} (h : pivotProduct r V ≠ 0) :
    ContDiffAt ℝ 2 (difference r k j i) V := by
  have H := (pivotProduct_ne r V).mp h
  have e (i : Fin n) := (eval_smooth r i).contDiffAt.norm ℝ (H i)
  have f (i : Fin n) := div_smooth (eval_smooth k i).contDiffAt
    (eval_smooth r i).contDiffAt (H i)
  exact ((f i).sub (f j)).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
    ((e i).div (e j) (norm_ne_zero_iff.mpr (H j))))

theorem affine_smooth (i l : Fin n) : Smooth r (affine r k j L i l) := by
  intro V h
  apply L.contDiff.contDiffAt.comp V
  have a := difference_smooth r k j i h
  have b := difference_smooth r k j l h
  unfold pairCoeff
  split_ifs <;> fun_prop

theorem difference_phase (V : Frame n) (h : InChart V r) (i : Fin n) :
    phase (V r i) (V r j) * difference r k j i V = projected V r k j i := by
  rw [projected_eq V r h,difference]
  change _ = (V k i / V r i - V k j / V r j) * V r i / V r j
  rw [mul_left_comm,phase_ratio,mul_div_assoc]


theorem pair_inverse (V : Frame n) (hv : InChart V r) (i l : Fin n) :
    (phase (V r i) (V r l)).re • pairCoeff r k j i l V -
    (phase (V r l) (V r i)).im • pairCoeff r k j l i V = affineNoise V r k j i l := by
  simp only [pairCoeff,Complex.real_smul,affineNoise]
  rcases lt_trichotomy i l with h|rfl|h
  · rw [upper j _ h]
    by_cases hj : l = j
    · subst j
      simp only [h,h.not_gt,h.ne,ite_true,ite_false,sub_zero,add_zero,
        phase_swap (V r i) (V r l),Complex.conj_im,Complex.ofReal_neg]
      rw [← difference_phase r k l V hv i]
      conv_rhs => lhs; rw [← Complex.re_add_im (phase (V r i) (V r l))]
      ring
    by_cases hi : i = j
    · subst j
      simp only [h,h.not_gt,h.ne.symm,ite_true,ite_false,zero_sub,zero_add,
        phase_swap (V r l) (V r i),Complex.conj_re]
      rw [← difference_phase r k i V hv l]
      conv_rhs => arg 1; lhs; rw [← Complex.re_add_im (phase (V r l) (V r i))]
      ring
    simp [hj,hi]
  · by_cases hi : i = j
    · subst j; simp [noise_diagonal,projected_eq V r hv]
    simp [noise_diagonal,hi]
  rw [lower j _ h]
  by_cases hj : i = j
  · subst j
    simp only [h,h.not_gt,h.ne,ite_true,ite_false,add_zero,sub_zero,
      phase_swap (V r l) (V r i),Complex.conj_re]
    rw [← difference_phase r k i V hv l]
    conv_rhs => lhs; lhs; rw [← Complex.re_add_im (phase (V r l) (V r i))]
    ring_nf
    simp [Complex.I_sq]
    ring
  by_cases hi : l = j
  · subst j
    simp only [h,h.not_gt,h.ne.symm,ite_true,ite_false,zero_add,zero_sub,
      phase_swap (V r i) (V r l),Complex.conj_im,Complex.ofReal_neg]
    rw [← difference_phase r k l V hv i]
    conv_rhs => lhs; lhs; rw [← Complex.re_add_im (phase (V r i) (V r l))]
    ring_nf
    simp [Complex.I_sq]
    ring
  simp [hi,hj]

theorem pull_affine (V : Frame n) (hv : InChart V r) (i l : Fin n) :
    pull (twist r) (affine r k j L) i l V = ratioField r k j L i l V := by
  rw [pull,twist_apply hv,ratio_field,← pair_inverse r k j V hv]
  simp only [Rotate.row,affine,map_sub,map_smul,smul_eq_mul,mul_comm]

end FlagAreas.Polar
