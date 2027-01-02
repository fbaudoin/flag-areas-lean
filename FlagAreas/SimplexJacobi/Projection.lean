module

public import FlagAreas.SimplexJacobi.Block

/-! Orthogonal projections onto each degree space. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {u : Shape (n+1)} {x y : Coord (n+1)}



theorem block_poly (u : Shape (n+1)) (x : Coord (n+1)) (d : ℕ) :
    Poly d (fun z => block u x z d) := by
  refine Poly.sum _ (F := fun τ z => normalized u τ x * normalized u τ z) ?_
  intro τ hτ
  exact ((normalized_poly u τ).mono ((mem_level τ d).mp hτ).le).scale _

theorem block_symm (u : Shape (n+1)) (x y : Coord (n+1)) (d : ℕ) :
    block u x y d = block u y x d := by simp only [block,mul_comm]

variable {f : Coord (n+1) → ℝ}

theorem apply_block (u : Shape (n+1)) (x : Coord (n+1)) (d : ℕ) (hf : Poly m f) :
    pair u (fun z => block u x z d) f =
      ∑ τ ∈ level n d, normalized u τ x * pair u (normalized u τ) f := by
  have H (τ : Index n) := compact_int (((normalized_poly u τ).scale
    (normalized u τ x)).mul hf).continuous (support u)
  unfold pair avg block
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun τ _ => H τ)]
  simp_rw [mul_assoc,integral_const_mul]

theorem project_mode (u : Shape (n+1)) (x : Coord (n+1)) (d : ℕ) (σ : Index n) :
    pair u (fun z => block u x z d) (normalized u σ) =
      if degree σ = d then normalized u σ x else 0 := by
  rw [apply_block u x d (normalized_poly u σ)]
  unfold pair
  simp [orthonormal]

theorem projection (u : Shape (n+1)) (x y : Coord (n+1)) (d m : ℕ) :
    pair u (fun z => block u x z d) (fun z => block u y z m) =
      if d = m then block u x y d else 0 := by
  rw [apply_block u x d (block_poly u y m)]
  by_cases h : d = m
  · rw [ite_eq_left h,block]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [swap,project_mode,ite_eq_left (((mem_level τ d).mp hτ).trans h)]
  rw [ite_eq_right h]
  refine Finset.sum_eq_zero fun τ hτ => ?_
  rw [swap,project_mode,(mem_level τ d).mp hτ,ite_eq_right h,mul_zero]

end FlagAreas.SimplexJacobi
