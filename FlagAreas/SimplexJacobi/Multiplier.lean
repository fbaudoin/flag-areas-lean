module

public import FlagAreas.SimplexJacobi.Recurrence

/-! Identify all multipliers by their recurrence and their limit at infinity. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {u : Shape (n+1)} {x y : Coord (n+1)}



theorem loss_pos (u : Shape (n+1)) (d : ℕ) : 0 < loss u (d+1) := by
  have ha := sum_pos u
  rw [loss]
  push_cast
  rw [← add_assoc,add_sub_cancel_right]
  positivity

theorem factor_step (u : Shape (n+1)) (d i : ℕ) :
    loss u (d+1) * factor (sum u) d i =
      (loss u (d+1) - loss u i) * factor (sum u) (d+1) i := by
  have ha := sum_pos u
  induction i with
  | zero => simp [loss]
  | succ i ih =>
    rw [factor_succ,factor_succ,← mul_assoc,ih]
    unfold loss
    push_cast
    field_simp
    ring

theorem cross (u : Shape (n+1)) (τ : Index n) (hx : Simplex x) (h : d ≤ m) :
    component u τ (kernel u d x) * factor (sum u) m (degree τ) =
      factor (sum u) d (degree τ) * component u τ (kernel u m x) := by
  induction h using Nat.decreasingInduction with
  | self => exact mul_comm _ _
  | of_succ d hd ih =>
    apply mul_left_cancel₀ (loss_pos u d).ne'
    rw [← mul_assoc,← mul_assoc,recurrence u τ hx,factor_step,mul_assoc,ih,mul_assoc]

theorem multiplier_eq (u : Shape (n+1)) (τ : Index n) (hx : Simplex x) (d : ℕ) :
    component u τ (kernel u d x) = factor (sum u) d (degree τ) * raw u τ x := by
  have H := (factor_limit (sum u) (degree τ)).const_mul (component u τ (kernel u d x))
  rw [mul_one] at H
  refine tendsto_nhds_unique (H.congr' ?_)
    ((kernel_limit u hx (raw_poly u τ)).const_mul (factor (sum u) d (degree τ)))
  filter_upwards [eventually_ge_atTop d] with m hm
  exact cross u τ hx hm

theorem finite_expansion (u : Shape (n+1)) (hx : Simplex x) (hy : Simplex y) (d : ℕ) :
    ∑ τ ∈ indices n d, factor (sum u) d (degree τ) *
      (normalized u τ x * normalized u τ y) = kernel u d x y := by
  rw [← poly_expansion u (kernel_poly u d x) hy]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [multiplier_eq u τ hx,normalized,normalized,div_mul_div_comm,
    Real.mul_self_sqrt (normSq_pos u τ).le]
  ring

end FlagAreas.SimplexJacobi
