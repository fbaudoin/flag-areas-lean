module

public import FlagAreas.Jacobi.Pair
public import FlagAreas.Spectral.Polynomial

/-! Shifted Jacobi polynomials in homogeneous coordinates. The two-term
recursion takes successive differences of normalized beta moments. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.Jacobi

variable {a b z w : ℝ} {m k d : ℕ} {f g : ℝ → ℝ}

def homogeneous (a b : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => (beta a b)⁻¹
  | m+1, z, w => z * homogeneous (a+1) b m z w - w * homogeneous a (b+1) m z w

def jac (a b : ℝ) (m : ℕ) (z : ℝ) := homogeneous a b m z (1-z)

theorem homogeneous_scale (a b c z w : ℝ) (m : ℕ) :
    homogeneous a b m (c*z) (c*w) = c^m * homogeneous a b m z w := by
  induction m generalizing a b with
  | zero => simp [homogeneous]
  | succ m ih => rw [homogeneous,homogeneous,ih,ih,pow_succ];ring

theorem homogeneous_poly {n : ℕ} {X Y : Coord n → ℝ} (hx : Poly 1 X) (hy : Poly 1 Y)
    (a b : ℝ) (m : ℕ) : Poly m (fun x => homogeneous a b m (X x) (Y x)) := by
  induction m generalizing a b with
  | zero => exact Poly.const _
  | succ m ih =>
    simp only [homogeneous]
    exact ((hx.mul (ih _ _)).sub (hy.mul (ih _ _))).mono (by omega)

theorem jac_succ (a b : ℝ) (m : ℕ) (z : ℝ) :
    jac a b (m+1) z = z * jac (a+1) b m z - (1-z) * jac a (b+1) m z := rfl

@[fun_prop] theorem jac_cont (a b : ℝ) (m : ℕ) : Continuous (jac a b m) := by
  induction m generalizing a b with
  | zero => exact continuous_const
  | succ m ih =>
    change Continuous (fun z => jac a b (m+1) z)
    simp_rw [jac_succ]
    exact (continuous_id.mul (ih _ _)).sub ((continuous_const.sub continuous_id).mul (ih _ _))

def moment (a b : ℝ) (m k : ℕ) := pair a b (fun z => jac a b m z * z^k)

theorem moment_step (ha : 0 < a) (hb : 0 < b) (m k : ℕ) :
    moment a b (m+1) k = moment (a+1) b m k - moment a (b+1) m k := by
  unfold moment
  simp_rw [jac_succ,sub_mul (_ * jac _ _ _ _),mul_assoc]
  have h := shift_right a b (fun z => jac a (b+1) m z * z^k) 1
  simp only [pow_one,Nat.cast_one] at h
  rw [pair_sub ha hb (by fun_prop) (by fun_prop),shift_left,h]

theorem moment_high (ha : 0 < a) (hb : 0 < b) (m k : ℕ) :
    moment a b m (m+k) =
      rising (k+1) m * rising (a+m) k / rising (a+b+m) (m+k) := by
  induction m generalizing a b k with
  | zero =>
    simp only [moment,jac,homogeneous,pair_scale,beta_moment ha hb,Nat.zero_add,
      Nat.cast_zero,add_zero,rising,one_mul]
    have := (beta_pos ha hb).ne'
    rw [← mul_div_assoc,← mul_assoc,inv_mul_cancel₀ this,one_mul]
  | succ m ih =>
    rw [moment_step ha hb,show m+1+k = m+(k+1) by omega,ih (by positivity) hb,ih ha (by positivity)]
    push_cast
    rw [show a+1+b+m = a+b+(m+1) by ring,show a+(b+1)+m = a+b+(m+1) by ring,
      show a+1+m = a+m+1 by ring,← sub_div,← mul_sub,rising_diff,show rising (k+1) (m+1) = ((k:ℝ)+1)*rising ((k:ℝ)+1+1) m by rfl]
    rw [show a+(m+1) = a+m+1 by ring]
    ring

theorem moment_low (ha : 0 < a) (hb : 0 < b) (h : k < m) : moment a b m k = 0 := by
  induction m generalizing a b with
  | zero => omega
  | succ m ih =>
    rw [moment_step ha hb]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with h'|rfl
    · rw [ih (by positivity) hb h',ih ha (by positivity) h',sub_self]
    have H := moment_high (show 0 < a+1 by positivity) hb k 0
    have K := moment_high ha (show 0 < b+1 by positivity) k 0
    simp only [Nat.add_zero,rising,show a+1+b = a+(b+1) by ring] at H K
    rw [H,K,sub_self]

theorem moment_diag (ha : 0 < a) (hb : 0 < b) (m : ℕ) : 0 < moment a b m m := by
  have H := moment_high ha hb m 0
  simp only [Nat.add_zero] at H
  rw [H]
  exact div_pos (mul_pos (rising_pos (by positivity) _) (rising_pos (by positivity) _))
    (rising_pos (by positivity) _)

end FlagAreas.Jacobi
