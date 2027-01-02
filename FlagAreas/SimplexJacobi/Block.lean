module

public import FlagAreas.SimplexJacobi.Bounds

/-! Degree blocks of the Jacobi expansion and diagonal bounds. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {u : Shape (n+1)} {x y : Coord (n+1)}



def block (u : Shape (n+1)) (x y : Coord (n+1)) (d : ℕ) :=
  ∑ τ ∈ level n d, normalized u τ x * normalized u τ y

theorem group_levels (F : Index n → ℝ) (d : ℕ) :
    ∑ i ∈ Finset.range (d+1), ∑ τ ∈ level n i, F τ = ∑ τ ∈ indices n d, F τ := by
  have he (i : ℕ) (h : i ∈ Finset.range (d+1)) :
      level n i = (indices n d).filter fun τ => degree τ = i := by
    ext τ
    rw [mem_level,Finset.mem_filter,mem_indices]
    have := Finset.mem_range.mp h
    omega
  calc
    _ = ∑ i ∈ Finset.range (d+1), ∑ τ ∈ indices n d, if degree τ = i then F τ else 0 :=
      Finset.sum_congr rfl fun i hi => by rw [he i hi,Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ hτ => ?_
      simp [(mem_indices τ d).mp hτ]

theorem blocks (u : Shape (n+1)) (hx : Simplex x) (hy : Simplex y) (d : ℕ) :
    ∑ i ∈ Finset.range (d+1), factor (sum u) d i * block u x y i = kernel u d x y := by
  rw [← finite_expansion u hx hy d,← group_levels]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [block,Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ ht => by rw [(mem_level τ i).mp ht]

theorem block_nonneg (u : Shape (n+1)) (x : Coord (n+1)) (d : ℕ) :
    0 ≤ block u x x d := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem block_diag (u : Shape (n+1)) (hx : Simplex x) (d : ℕ) :
    block u x x d ≤ ((size u + d)^d)^4 := by
  have h : factor (sum u) d d * block u x x d ≤ ((size u + d)^2)^d := by
    apply le_trans _ (kernel_bound u d hx hx)
    rw [← blocks u hx hx d]
    exact Finset.single_le_sum (f := fun i => factor (sum u) d i * block u x x i)
      (fun i _ => mul_nonneg (factor_nonneg u _ _) (block_nonneg u x _)) (Finset.mem_range.mpr (Nat.lt_succ_self d))
  apply (le_mul_of_one_le_left (block_nonneg u x d) (factor_lower u d)).trans
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((size u + d)^2)^d)).trans_eq
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  ring

theorem block_bound (u : Shape (n+1)) (hx : Simplex x) (hy : Simplex y) (d : ℕ) :
    |block u x y d| ≤ ((size u + d)^d)^4 := by
  have h : |block u x y d| ≤ (block u x x d + block u y y d)/2 := by
    unfold block
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [← Finset.sum_add_distrib,Finset.sum_div]
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (normalized u τ x - normalized u τ y),
      sq_nonneg (normalized u τ x + normalized u τ y)]
  linarith [block_diag u hx d,block_diag u hy d]

end FlagAreas.SimplexJacobi
