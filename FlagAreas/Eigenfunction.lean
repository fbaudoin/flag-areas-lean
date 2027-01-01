module

public import FlagAreas.Jacobi
public import FlagAreas.Transform
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! The joint radial and angular generator of §4.2 on the positive orthant. -/

open Filter Topology Complex Function

@[expose] public noncomputable section

namespace FlagAreas

variable {n : ℕ}

abbrev Coord (n : ℕ) := Fin n → ℝ

/-- Coordinate derivative in ambient coordinates before restricting to the simplex. -/
def D (j : Fin n) (f : Coord n → ℂ) (x : Coord n) :=
  deriv (fun t => f (update x j t)) (x j)

/-- Logarithmic representation, used only at positive radial coordinates. -/
def mode (u x a : Coord n) : ℂ :=
  cexp (↑(∑ j, Real.log (x j) * (|u j| / 2)) + ↑(∑ j, a j * u j) * I)

theorem mode_eq (u x a : Coord n) (hx : ∀ j, 0 < x j) :
    mode u x a = ((∏ j, x j ^ (|u j| / 2) : ℝ) : ℂ) * cexp (↑(∑ j, a j * u j) * I) := by
  rw [mode, Complex.exp_add, ← ofReal_exp, Real.exp_sum]
  congr 2
  exact Finset.prod_congr rfl fun j _ => (Real.rpow_def_of_pos (hx j) _).symm

private theorem sum_update_deriv (g : Fin n → ℝ → ℝ) (x : Coord n) (j : Fin n)
    (r : ℝ) (h : HasDerivAt (g j) r (x j)) :
    HasDerivAt (fun t => ∑ i, g i (update x j t i)) r (x j) := by
  have H (i : Fin n) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun t => g i (update x j t i)) (if i = j then r else 0) (x j) := by
    by_cases hi : i = j
    · subst i
      simpa using h
    · simp [hi, update_of_ne, hasDerivAt_const]
  simpa using HasDerivAt.fun_sum H

private theorem radialD (u x a : Coord n) (j : Fin n) (hj : 0 < x j) :
    HasDerivAt (fun t => mode u (update x j t) a)
      (mode u x a * ↑(|u j| / 2 / x j)) (x j) := by
  have H := sum_update_deriv (fun i y => Real.log y * (|u i| / 2)) x j _
    (((hasDerivAt_id' (x j)).log hj.ne').mul_const (|u j| / 2))
  simpa [mode, div_eq_mul_inv, mul_comm] using
    (H.ofReal_comp.add_const (↑(∑ j, a j * u j) * I)).cexp

private theorem angleD (u x a : Coord n) (j : Fin n) :
    HasDerivAt (fun t => mode u x (update a j t))
      (mode u x a * (u j * I)) (a j) := by
  have H := sum_update_deriv (fun i y => y * u i) a j _
    ((hasDerivAt_id' (a j)).mul_const (u j))
  simpa [mode] using ((H.ofReal_comp.mul_const I).const_add
    (↑(∑ j, Real.log (x j) * (|u j| / 2)) : ℂ)).cexp

theorem angleDD (u x a : Coord n) (j k : Fin n) :
    D k (D j (mode u x)) a = mode u x a * ↑(-(u j * u k)) := by
  have h : D j (mode u x) = fun b => mode u x b * (u j * I) :=
    funext fun b => (angleD u x b j).deriv
  rw [h, D, ((angleD u x a k).mul_const (u j * I)).deriv]
  push_cast
  ring_nf
  simp [I_sq]

theorem radialDD (u x a : Coord n) (hx : ∀ j, 0 < x j) (j k : Fin n) :
    D k (D j (fun y => mode u y a)) x =
      mode u x a * ↑((|u j| / 2 / x j) * (|u k| / 2 / x k) -
        (if j = k then |u j| / 2 / (x j)^2 else 0)) := by
  have h : (fun t => D j (fun y => mode u y a) (update x k t)) =ᶠ[𝓝 (x k)]
      (fun t => mode u (update x k t) a * ↑(|u j| / 2 / update x k t j)) := by
    filter_upwards [lt_mem_nhds (hx k)] with t ht
    apply (radialD _ _ _ _ _).deriv
    by_cases e : j = k
    · simpa [e]
    · simpa [e] using hx j
  rw [D, h.deriv_eq]
  by_cases e : j = k
  · subst k
    have H := (hasDerivAt_const (x j) (|u j| / 2)).div (hasDerivAt_id' (x j)) (hx j).ne'
    simp only [update_self, ite_true]
    refine Eq.trans ((radialD u x a j (hx j)).mul H.ofReal_comp).deriv ?_
    simp only [Pi.div_apply, update_eq_self]
    push_cast
    ring
  · simp only [update_of_ne e, ite_eq_right e, sub_zero]
    rw [((radialD u x a k (hx k)).mul_const (↑(|u j| / 2 / x j) : ℂ)).deriv]
    push_cast
    ring

/-- Joint generator in §4.2, with ordered off-diagonal terms. -/
def jointGenerator (f : Coord n → Coord n → ℂ) (x a : Coord n) : ℂ :=
  (∑ j, (↑(2 * x j * (1 - x j)) * D j (D j (fun y => f y a)) x +
    ↑(2 * (1 - (n : ℝ) * x j)) * D j (fun y => f y a) x +
    ↑((1 - x j) / (2 * x j)) * D j (D j (f x)) a)) +
  ∑ j, ∑ k ∈ Finset.univ.erase j,
    (↑(-2 * x j * x k) * D k (D j (fun y => f y a)) x +
      (1 / 2 : ℂ) * D k (D j (f x)) a)

def rate (u : Coord n) : ℝ :=
  ((n : ℝ) - 1) * (∑ j, |u j|) + crossTerm u / 2

private lemma diag_coeff (n : ℕ) (x u : ℝ) (hx : 0 < x) :
    2 * x * (1 - x) * (|u| / 2 / x * (|u| / 2 / x) - |u| / 2 / x ^ 2) +
      2 * (1 - n * x) * (|u| / 2 / x) + (1 - x) / (2 * x) * -(u * u) =
      -((n : ℝ) - 1) * |u| := by
  have H := diagonal_sub_potential n u x hx
  rw [show -((n : ℝ) - 1) * |u| = 2 * (-((n : ℝ) - 1) / 2 * |u|) by ring, ← H]
  unfold diagonal
  field_simp
  ring

theorem jointGenerator_mode (u x a : Coord n) (hx : ∀ j, 0 < x j) :
    jointGenerator (mode u) x a = mode u x a * ↑(-rate u) := by
  have hd (j : Fin n) : D j (fun y => mode u y a) x =
      mode u x a * ↑(|u j| / 2 / x j) := (radialD u x a j (hx j)).deriv
  unfold jointGenerator rate crossTerm
  rw [neg_add, ← neg_mul, Finset.sum_div, ← Finset.sum_neg_distrib,
    Finset.mul_sum, ofReal_add, mul_add, ofReal_sum, ofReal_sum,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [radialDD u x a hx, hd, angleDD, ite_eq_left (rfl : j = j), ← diag_coeff n (x j) (u j) (hx j)]
    push_cast
    ring
  · apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_div, ← Finset.sum_neg_distrib, ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have e := (Finset.mem_erase.mp hk).1.symm
    rw [radialDD u x a hx, angleDD, ite_eq_right e, abs_mul]
    have hj : (x j : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hx j).ne'
    have hk' : (x k : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hx k).ne'
    push_cast
    field_simp
    ring

end FlagAreas
