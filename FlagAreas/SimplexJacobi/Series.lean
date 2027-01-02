module

public import FlagAreas.SimplexJacobi.Block

/-! A summable majorant on each positive time interval, uniform in both endpoints. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {u : Shape (n+1)} {x y : Coord (n+1)}



variable {t T : ℝ}

def speed (u : Shape n) := min (sum u) 1

theorem speed_pos (u : Shape (n+1)) : 0 < speed u :=
  lt_min (sum_pos u) zero_lt_one

theorem loss_bound (u : Shape (n+1)) (d : ℕ) :
    speed u * (d:ℝ)^2 ≤ loss u d := by
  cases d with
  | zero => simp [loss]
  | succ d =>
    have h : speed u ≤ sum u := min_le_left _ _
    have k : speed u ≤ 1 := min_le_right _ _
    rw [loss,sq,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) d]

def bound (u : Shape n) (T : ℝ) (i : ℕ) :=
  majorant (size u) (speed u * T / 16) (4*i)

theorem summable_bound (u : Shape (n+1)) (hT : 0 < T) : Summable (bound u T) :=
  (majorant_summable (zero_le_one.trans (size_one u))
    (show 0 < speed u * T / 16 from div_pos (mul_pos (speed_pos u) hT) (by norm_num))).comp_injective
      (i := fun i : ℕ => 4*i) (by intro i j h;dsimp at h;omega)

def term (u : Shape (n+1)) (x y : Coord (n+1)) (i : ℕ) (t : ℝ) :=
  block u x y i * Real.exp (-loss u i * t)

theorem term_bound (u : Shape (n+1)) (hx : Simplex x) (hy : Simplex y)
    (hT : 0 < T) (ht : T ≤ t) (i : ℕ) :
    ‖term u x y i t‖ ≤ bound u T i := by
  have ha := size_one u
  have hp := speed_pos u
  rw [Real.norm_eq_abs, term, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul _ (Real.exp_le_exp.mpr _) (Real.exp_pos _).le (growth_nonneg (zero_le_one.trans ha) _)
  · apply (block_bound u hx hy i).trans
    unfold growth
    rw [← pow_mul,Nat.mul_comm]
    have hi := Nat.cast_nonneg (α := ℝ) i
    apply le_trans _ (pow_le_pow_right₀ (by push_cast;linarith : 1 ≤ size u + ↑(4*i) + 4)
      (Nat.le_add_right (4*i) 4))
    exact pow_le_pow_left₀ (by linarith) (by push_cast;linarith) _
  · have h := mul_le_mul (loss_bound u i) ht hT.le
      ((by positivity : 0 ≤ speed u * (i:ℝ)^2).trans (loss_bound u i))
    push_cast
    have H : 0 ≤ (4*(i:ℝ))^2 * (2/(4*(i:ℝ)+1)) := by positivity
    linarith

def transition (u : Shape (n+1)) (x y : Coord (n+1)) (t : ℝ) := ∑' i, term u x y i t

theorem transition_symm (u : Shape (n+1)) (x y : Coord (n+1)) (t : ℝ) :
    transition u x y t = transition u y x t := by
  unfold transition
  exact tsum_congr fun i => by simp only [term,block,mul_comm]

theorem term_summable (u : Shape (n+1)) (hx : Simplex x) (hy : Simplex y) (ht : 0 < t) :
    Summable (fun i => term u x y i t) :=
  .of_norm_bounded (summable_bound u ht) (term_bound u hx hy ht le_rfl)

end FlagAreas.SimplexJacobi
