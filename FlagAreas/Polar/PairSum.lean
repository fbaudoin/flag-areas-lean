module

public import FlagAreas.Polar.Coupled

/-! Unpacking the antisymmetric real and symmetric imaginary increments. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Polar

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {r : Fin n}
    {s t T : ℝ} {M : Mesh T} [IsProbabilityMeasure P]

open Driver Rotate
variable {Y B : Noise n Ω} {c : Rates n} {D : Directions n} {a : ℝ}


def gamma (d : Fin n → Fin n → ℝ) (i j : Fin n) :=
  if i < j then d i j else if j < i then -d j i else 0

def xi (d : Fin n → Fin n → ℝ) (i j : Fin n) :=
  if i < j then d j i else if j < i then d i j else 0

theorem gamma_swap (d : Fin n → Fin n → ℝ) (i j : Fin n) :
    gamma d j i = -gamma d i j := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [gamma,h,h.not_gt]
  · simp [gamma]
  · simp [gamma,h,h.not_gt]

theorem xi_swap (d : Fin n → Fin n → ℝ) (i j : Fin n) :
    xi d j i = xi d i j := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [xi,h,h.not_gt]
  · simp [xi]
  · simp [xi,h,h.not_gt]

theorem pair_sum (r k j : Fin n) (V : Mat n) (d : Fin n → Fin n → ℝ) :
    ∑ i, ∑ l, d i l • pairCoeff r k j i l V =
      ∑ i, difference r k j i V * (↑(gamma d i j) + ↑(xi d i j) * Complex.I) := by
  let f (i l : Fin n) := if i < l then (d i l : ℂ)
    else if l < i then (d i l : ℂ) * Complex.I else 0
  let g (i l : Fin n) := if i < l then -(d i l : ℂ)
    else if l < i then (d i l : ℂ) * Complex.I else 0
  have E (i l : Fin n) : d i l • pairCoeff r k j i l V =
      (if l = j then difference r k j i V * f i l else 0) +
      (if i = j then difference r k j l V * g i l else 0) := by
    simp only [pairCoeff,Complex.real_smul,f,g]
    split_ifs <;> ring
  simp only [E,Finset.sum_add_distrib,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i j with h|rfl|h
  · simp [gamma,xi,f,g,h,h.not_gt]; ring
  · simp [gamma,xi,f,g]
  · simp [gamma,xi,f,g,h,h.not_gt]; ring

theorem angular_sum (r j : Fin n) (V : Mat n) (d : Fin n → Fin n → ℝ) :
    ∑ i, ∑ l, angular r j i l V * d i l =
      (∑ i, (‖V r i‖ / ‖V r j‖) * xi d i j) + Real.sqrt 2 * d j j := by
  let f (i l : Fin n) := if l < i then d i l else 0
  have E (i l : Fin n) : angular r j i l V * d i l =
      (if l = j then ‖V r i‖ / ‖V r j‖ * f i l else 0) +
      (if i = j then ‖V r l‖ / ‖V r j‖ * f i l else 0) +
      (if i = j then if l = j then Real.sqrt 2 * d i l else 0 else 0) := by
    rw [angular_eq]
    by_cases hi : i = j
    · subst i
      by_cases hl : l = j
      · subst l; simp [f]
      simp [f,hl,Ne.symm hl]
    by_cases hl : l = j
    · subst l; simp [f,hi]
    simp [hi,hl]
  simp only [E,Finset.sum_add_distrib,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i j with h|rfl|h
  · simp [xi,f,h,h.not_gt]
  · simp [xi,f]
  · simp [xi,f,h,h.not_gt]

end FlagAreas.Polar
