module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Algebra after substituting derivatives of the power product in Section 4.3.
Here the operator is Ĝ. The radial diffusion has generator 2 Ĝ. -/

@[expose] public section

namespace FlagAreas

noncomputable section

/-- Diagonal part of Ĝf/f for the factor x^(|u|/2). -/
def diagonal (n : ℕ) (u x : ℝ) : ℝ :=
  |u| / 2 * (|u| / 2 - 1) * ((1 - x) / x) + |u| / 2 * (1 / x - n)

theorem diagonal_sub_potential (n : ℕ) (u x : ℝ) (hx : 0 < x) :
    diagonal n u x - u ^ 2 / 4 * ((1 - x) / x) = -((n : ℝ) - 1) / 2 * |u| := by
  unfold diagonal
  conv_lhs => rw [← sq_abs u]
  field_simp
  ring

/-- Cancellation before applying Itô's formula. This is the algebraic
identity only. The differential operator computation is still required. -/
theorem jacobi_cancellation {n : ℕ} (u x : Fin n → ℝ) (hx : ∀ j, 0 < x j) :
    (∑ j, diagonal n (u j) (x j)) -
      (∑ j, ∑ k ∈ Finset.univ.erase j, |u j * u k| / 4) -
      (∑ j, u j ^ 2 / 4 * ((1 - x j) / x j)) =
    -((n : ℝ) - 1) / 2 * (∑ j, |u j|) -
      (∑ j, ∑ k ∈ Finset.univ.erase j, |u j * u k|) / 4 := by
  rw [sub_right_comm, ← Finset.sum_sub_distrib, Finset.mul_sum]
  simp_rw [diagonal_sub_potential n _ _ (hx _), Finset.sum_div]

end

end FlagAreas
