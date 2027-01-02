module

public import FlagAreas.SimplexJacobi.Weak

/-! The real resolvent set and the discrete spectrum of the closed operator. -/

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


def Resolvent (u : Shape (n+1)) (r : ℝ) :=
  ∃ R : Space u →L[ℝ] Space u, ∀ f g : Space u, Graph f (r • f - g) ↔ R g = f

theorem loss_top (u : Shape (n+1)) : Tendsto (loss u) atTop atTop := by
  apply tendsto_atTop_mono' _ _ (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2] with d hd
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [sum_pos u])

theorem loss_strict (u : Shape (n+1)) : StrictMono (loss u) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [loss,loss]
  push_cast
  linarith [sum_pos u,Nat.cast_nonneg (α := ℝ) i]

theorem resolvent_of_ne (u : Shape (n+1)) (r : ℝ) (h : ∀ τ : Index n, r ≠ -loss u (degree τ)) :
    Resolvent u r := by
  obtain ⟨C,hC⟩ := (tendsto_atTop_add_const_left _ r (loss_top u)).inv_tendsto_atTop.norm.bddAbove_range
  let a (τ : Index n) := (r + loss u (degree τ))⁻¹
  have ha (τ : Index n) : ‖a τ‖ ≤ C := hC (Set.mem_range_self (degree τ))
  have hn (τ : Index n) : r + loss u (degree τ) ≠ 0 := by
    intro e
    exact h τ (by linarith)
  refine ⟨diagonalMap u a ha,fun f g => ⟨fun H => ext fun τ => ?_,fun H τ => ?_⟩⟩
  · have E := H τ
    rw [coord_sub,coord_scale] at E
    rw [diagonal_coord,show a τ = (r + loss u (degree τ))⁻¹ from rfl,← div_eq_inv_mul,div_eq_iff (hn τ)]
    linarith
  · have E := congrArg (fun v => coord v τ) H
    change coord (diagonalMap u a ha g) τ = coord f τ at E
    rw [diagonal_coord,show a τ = (r + loss u (degree τ))⁻¹ from rfl,← div_eq_inv_mul,div_eq_iff (hn τ)] at E
    rw [coord_sub,coord_scale]
    linarith

theorem resolvent_iff (u : Shape (n+1)) (r : ℝ) :
    Resolvent u r ↔ ∀ τ : Index n, r ≠ -loss u (degree τ) := by
  refine ⟨?_,resolvent_of_ne u r⟩
  rintro ⟨R,hR⟩ τ rfl
  have H := (hR (basis u τ) 0).mp (by rw [sub_zero];exact graph_basis u τ)
  rw [map_zero] at H
  exact (basis u).orthonormal.ne_zero τ H.symm

theorem spectrum (u : Shape (n+1)) (hn : 0 < n) (r : ℝ) :
    ¬ Resolvent u r ↔ ∃ d : ℕ, r = -loss u d := by
  rw [resolvent_iff,not_forall]
  constructor
  · rintro ⟨τ,h⟩
    exact ⟨degree τ,not_ne_iff.mp h⟩
  · rintro ⟨d,rfl⟩
    let j : Fin n := ⟨0,hn⟩
    refine ⟨fun i => if i = j then d else 0,?_⟩
    simp [degree]

end FlagAreas.SimplexJacobi
