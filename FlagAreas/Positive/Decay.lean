module

public import FlagAreas.Bridge.Turns

/-! Gaussian decay dominates the exponential growth of complex line restrictions. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet
open FlagAreas.Bridge
open scoped RealInnerProductSpace

@[expose] public noncomputable section

namespace FlagAreas.Positive

variable {n : ℕ} {u x y : Coord n} {r b t s : ℝ}

def decay (b t : ℝ) := t * min 1 (b^2) * (2 * π)^2 / 2

theorem decay_pos (ht : 0 < t) (hb : b ≠ 0) : 0 < decay b t := by
  unfold decay
  positivity

theorem gaussian (hn : 2 ≤ n) (hx : inside x) (hy : inside y) (ht : 0 < t)
    (b : ℝ) (u : State n) :
    ‖phi b t x y (Inversion.scale u)‖ ≤ Real.exp (-decay b t * ‖u‖^2) := by
  refine (phi_bound hn hx hy ht b _).trans_eq ?_
  have H (v : State n) : (∑ j, v j ^ 2) = ‖v‖^2 := by
    simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]
  rw [Winding.envelope,Berger.floorRate,H,Inversion.scale,norm_smul,Real.norm_eq_abs,abs_neg,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  unfold decay
  ring_nf

def slope (v u : State n) : ℂ := 2 * π * Complex.I * ↑⟪v,u⟫

theorem slope_bound (v u : State n) : ‖slope v u‖ ≤ 2 * π * ‖v‖ * ‖u‖ := by
  simp only [slope,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Complex.norm_ofNat,
    Real.norm_eq_abs,abs_of_pos pi_pos]
  rw [mul_assoc (2*π)]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)

theorem majorize {c : ℝ} (hc : 0 < c) (M a : ℝ) :
    M*a + -c*a^2 ≤ M^2/(2*c) + -(c/2)*a^2 := by
  have H : 0 ≤ (M-c*a)^2 := sq_nonneg _
  field_simp
  nlinarith


def majorant (M c : ℝ) (u : State n) :=
  Real.exp (M^2/(2*c)) * Real.exp (-(c/2)*‖u‖^2)

theorem majorant_int {c : ℝ} (hc : 0 < c) (M : ℝ) :
    Integrable (majorant (n := n) M c) := by
  apply Integrable.const_mul
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (half_pos hc)]
  positivity

def term (b t : ℝ) (x y : Coord n) (v : State n) (z : ℂ) (u : State n) :=
  Complex.exp (z * slope v u) * phi b t x y (Inversion.scale u)

def growth (v : State n) (R : ℝ) := (R+1) * (2 * π * ‖v‖)

theorem dominate (hn : 2 ≤ n) (hx : inside x) (hy : inside y) (ht : 0 < t)
    (hb : b ≠ 0) (v u : State n) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    Real.exp ‖slope v u‖ * ‖term b t x y v z u‖ ≤
      majorant (growth v R) (decay b t) u := by
  rw [term,norm_mul,Complex.norm_exp,← mul_assoc,← Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (gaussian hn hx hy ht b u)
    (Real.exp_pos _).le).trans ?_
  rw [majorant,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  refine le_trans ?_ (majorize (decay_pos ht hb) _ _)
  apply add_le_add_left
  have H := (Complex.re_le_norm (z * slope v u)).trans
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _)))
  unfold growth
  rw [mul_assoc (R+1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (slope_bound v u)
    (add_nonneg ((norm_nonneg _).trans hz) zero_le_one))
  linarith

end FlagAreas.Positive
