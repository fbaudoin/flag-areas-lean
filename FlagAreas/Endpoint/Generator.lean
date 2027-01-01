module

public import FlagAreas.Endpoint.Coefficients
public import FlagAreas.Angular

/-! Generator of a Fourier mode weighted by a radial polynomial. -/

open Filter Topology Complex Function

@[expose] public noncomputable section

namespace FlagAreas.Endpoint

variable {n : ℕ}

variable (u : Coord n) (k : Index n) {x : Coord n} (a : Coord n)

theorem mixed_lower (hx : ∀ j, 0 < x j) (i : Fin n) :
    mixed u k x a * ↑(gain u k i / x i) =
      mixed u (lower k i) x a * ↑(gain u k i) := by
  by_cases hi : k i = 0
  · simp [gain,hi]
  rw [mixed_eq u k a hx, mixed_eq u (lower k i) a hx, ← power_lower k x hi]
  have h : (x i : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hx i).ne'
  push_cast
  field_simp

theorem mixed_diagonal (hx : ∀ j, 0 < x j) (i : Fin n) :
    (↑(2 * x i * (1 - x i)) * D i (D i (fun y => mixed u k y a)) x +
      ↑(2 * (1 - (n : ℝ) * x i)) * D i (fun y => mixed u k y a) x +
      ↑((1 - x i) / (2 * x i)) * D i (D i (mixed u k x)) a) =
      mixed u (lower k i) x a * ↑(gain u k i) -
      mixed u k x a * ↑(((n:ℝ)-1) * |u i| + (2 * ((n:ℝ)-1) * k i + gain u k i)) := by
  rw [mixedDD u k a hx, ite_eq_left rfl, mixedD u k a hx, mixed_angle,
    ← mixed_lower u k a hx, ← mul_sub, ← ofReal_sub, ← diagonal_eq u k i (x i) (hx i)]
  push_cast
  ring

theorem mixed_off (hx : ∀ j, 0 < x j) (i j : Fin n) (hij : i ≠ j) :
    ↑(-2 * x i * x j) * D j (D i (fun y => mixed u k y a)) x +
      (1 / 2 : ℂ) * D j (D i (mixed u k x)) a =
      -(mixed u k x a * ↑((u i * u j + |u i * u j|)/2 + interaction u k i j)) := by
  rw [mixedDD u k a hx,ite_eq_right hij, sub_zero,mixed_angle,← mul_neg (mixed u k x a),
    ← ofReal_neg,← off_eq u k i j (x i) (x j) (hx i) (hx j)]
  push_cast
  ring

theorem joint_mixed (hx : ∀ j, 0 < x j) :
    jointGenerator (mixed u k) x a =
      (∑ i, mixed u (lower k i) x a * ↑(gain u k i)) -
      mixed u k x a * ↑(rate u + loss u (degree k)) := by
  unfold jointGenerator
  simp_rw [mixed_diagonal u k a hx]
  have he (i : Fin n) :
      (∑ j ∈ Finset.univ.erase i, (↑(-2 * x i * x j) *
        D j (D i (fun y => mixed u k y a)) x + (1/2:ℂ) * D j (D i (mixed u k x)) a)) =
      ∑ j ∈ Finset.univ.erase i, -(mixed u k x a *
        ↑((u i * u j + |u i * u j|)/2 + interaction u k i j)) :=
    Finset.sum_congr rfl fun j hj => mixed_off u k a hx i j (Finset.mem_erase.mp hj).1.symm
  simp_rw [he]
  rw [loss_eq,rate,crossTerm]
  simp only [Finset.sum_div]
  simp only [ofReal_add,ofReal_sum,Finset.sum_sub_distrib,
    Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.mul_sum,mul_add]
  ring

theorem angular_mixed (B : Angular n) (hx : ∀ j, 0 < x j) :
    angularGenerator B (mixed u k) x a =
      (∑ i, mixed u (lower k i) x a * ↑(gain u k i)) -
      mixed u k x a * ↑(rate u + quadratic B u + loss u (degree k)) := by
  rw [angularGenerator,joint_mixed u k a hx]
  have he : (∑ i, ∑ j, (B i j : ℂ) * D j (D i (mixed u k x)) a) =
      -(mixed u k x a * ↑(quadratic B u)) := by
    unfold quadratic
    simp only [mixed_angle, ofReal_sum,Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  rw [he]
  push_cast
  ring

end FlagAreas.Endpoint
