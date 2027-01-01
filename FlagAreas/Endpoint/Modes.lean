module

public import FlagAreas.Eigenfunction

/-! Fourier tests multiplied by arbitrary radial monomials. -/

open Filter Topology Complex Function

@[expose] public noncomputable section

namespace FlagAreas.Endpoint

variable {n : ℕ}

abbrev Index (n : ℕ) := Fin n → ℕ

def degree (k : Index n) : ℕ := ∑ j, k j

def lower (k : Index n) (j : Fin n) : Index n := update k j (k j - 1)

def power (k : Index n) (x : Coord n) : ℝ := ∏ j, x j ^ k j

def freq (u : Coord n) (k : Index n) : Coord n := fun j => |u j| + 2 * k j

def mixed (u : Coord n) (k : Index n) (x a : Coord n) :=
  mode (freq u k) x 0 * mode u 1 a

theorem freq_abs (u : Coord n) (k : Index n) (j : Fin n) :
    |freq u k j| = |u j| + 2 * k j := abs_of_nonneg (by unfold freq; positivity)

theorem mixed_eq (u : Coord n) (k : Index n) {x : Coord n} (a : Coord n)
    (hx : ∀ j, 0 < x j) :
    mixed u k x a = mode u x a * ↑(power k x) := by
  have he (j : Fin n) : x j ^ (|freq u k j| / 2) =
      x j ^ (|u j| / 2) * x j ^ k j := by
    rw [freq_abs, show (|u j| + 2 * (k j : ℝ))/2 = |u j|/2 + k j by ring,
      Real.rpow_add (hx j), Real.rpow_natCast]
  rw [mixed, mode_eq _ _ _ hx, mode_eq u x a hx]
  simp only [he,Finset.prod_mul_distrib,power,Pi.zero_apply,zero_mul,Finset.sum_const_zero,
    ofReal_zero,Complex.exp_zero,mul_one,ofReal_mul]
  have h1 : mode u 1 a = cexp (↑(∑ j, a j * u j) * I) := by simp [mode]
  rw [h1]
  ring

theorem mixedD (u : Coord n) (k : Index n) {x : Coord n} (a : Coord n)
    (hx : ∀ j, 0 < x j) (i : Fin n) :
    D i (fun y => mixed u k y a) x =
      mixed u k x a * ↑((|u i| / 2 + k i) / x i) := by
  unfold mixed
  rw [D,deriv_mul_const_field,(radialD _ _ _ _ (hx i)).deriv,freq_abs]
  push_cast
  ring

theorem mixedDD (u : Coord n) (k : Index n) {x : Coord n} (a : Coord n)
    (hx : ∀ j, 0 < x j) (i j : Fin n) :
    D j (D i (fun y => mixed u k y a)) x =
      mixed u k x a * ↑(((|u i|/2 + k i) / x i) * ((|u j|/2 + k j) / x j) -
        (if i = j then (|u i|/2 + k i) / (x i)^2 else 0)) := by
  have he : D i (fun y => mixed u k y a) =
      fun y => D i (fun z => mode (freq u k) z 0) y * mode u 1 a := by
    funext y
    simp only [D,mixed,deriv_mul_const_field]
  rw [he,D,deriv_mul_const_field,← D,radialDD _ _ _ hx]
  simp only [mixed,freq_abs,show ∀ v w : ℝ, (v + 2*w)/2 = v/2+w by intros; ring]
  ring

theorem mixed_angle (u : Coord n) (k : Index n) (x a : Coord n) (i j : Fin n) :
    D j (D i (mixed u k x)) a = mixed u k x a * ↑(-(u i * u j)) := by
  have he : D i (mixed u k x) =
      fun b => mode (freq u k) x 0 * D i (mode u 1) b := by
    funext b
    simp only [D,mixed,deriv_const_mul_field]
  rw [he,D,deriv_const_mul_field,← D,angleDD,mixed,mul_assoc]

theorem power_lower (k : Index n) (x : Coord n) {i : Fin n} (hi : k i ≠ 0) :
    power (lower k i) x * x i = power k x := by
  unfold power lower
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => x j ^ k j) (Finset.mem_univ i)]
  rw [mul_assoc, update_self, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [update_of_ne (Finset.mem_erase.mp hj).1]

theorem degree_lower (k : Index n) {i : Fin n} (hi : k i ≠ 0) :
    degree (lower k i) + 1 = degree k := by
  unfold degree lower
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => k j) (Finset.mem_univ i)]
  rw [add_assoc, update_self, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
  congr 1
  exact Finset.sum_congr rfl fun j hj => update_of_ne (Finset.mem_erase.mp hj).1 _ _

end FlagAreas.Endpoint
