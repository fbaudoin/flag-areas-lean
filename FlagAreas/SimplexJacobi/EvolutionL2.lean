module

public import FlagAreas.SimplexJacobi.Graph

/-! Symmetric contractions on the Dirichlet Hilbert space. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {u : Shape (n+1)} {x y : Coord (n+1)}


open scoped RealInnerProductSpace InnerProductSpace
open Submodule
variable {τ σ : Index n}

variable {f g : Space u}


variable {t s : ℝ}

theorem loss_nonneg (u : Shape (n+1)) (d : ℕ) : 0 ≤ loss u d :=
  (mul_nonneg (speed_pos u).le (sq_nonneg _)).trans (loss_bound u d)

def damping (u : Shape (n+1)) (t : ℝ) (τ : Index n) :=
  Real.exp (-loss u (degree τ) * max t 0)

theorem damping_bound (u : Shape (n+1)) (t : ℝ) (τ : Index n) :
    ‖damping u t τ‖ ≤ 1 := by
  rw [damping,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (loss_nonneg u _)) (le_max_right _ _)

def evolution (u : Shape (n+1)) (t : ℝ) : Space u →L[ℝ] Space u :=
  diagonalMap u (damping u t) (damping_bound u t)

theorem evolution_coord (f : Space u) (t : ℝ) (τ : Index n) :
    coord (evolution u t f) τ = damping u t τ * coord f τ :=
  diagonal_coord _ _ _

theorem contraction (f : Space u) (t : ℝ) : ‖evolution u t f‖ ≤ ‖f‖ := by
  apply le_trans _ (one_mul ‖f‖).le
  apply norm_le zero_le_one
  intro τ
  rw [evolution_coord,norm_mul]
  exact mul_le_mul_of_nonneg_right (damping_bound u t τ) (norm_nonneg _)

@[simp] theorem evolution_zero (f : Space u) : evolution u 0 f = f := by
  apply ext
  intro τ
  simp [evolution_coord,damping]

theorem evolution_add (f : Space u) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    evolution u (t+s) f = evolution u t (evolution u s f) := by
  apply ext
  intro τ
  simp only [evolution_coord,damping,max_eq_left ht,max_eq_left hs,max_eq_left (add_nonneg ht hs),
    mul_add,Real.exp_add,mul_assoc]

theorem evolution_symm (f g : Space u) (t : ℝ) :
    ⟪evolution u t f,g⟫ = ⟪f,evolution u t g⟫ := by
  refine (parseval _ _).unique ?_
  convert parseval f (evolution u t g) using 1
  funext τ
  rw [evolution_coord,evolution_coord]
  ring

theorem evolution_basis (u : Shape (n+1)) (t : ℝ) (τ : Index n) :
    evolution u t (basis u τ) = damping u t τ • basis u τ := by
  apply ext
  intro σ
  rw [evolution_coord,coord_scale,coord_basis]
  split <;> simp_all

end FlagAreas.SimplexJacobi
