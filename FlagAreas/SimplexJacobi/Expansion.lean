module

public import FlagAreas.SimplexJacobi.Positive

/-! Unconditional summation of the complete multivariate Jacobi series. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {u : Shape (n+1)} {x y : Coord (n+1)}


variable {t : ℝ}

def mode (u : Shape (n+1)) (x y : Coord (n+1)) (t : ℝ) (τ : Index n) :=
  Real.exp (-loss u (degree τ) * t) * normalized u τ x * normalized u τ y

theorem level_sum (u : Shape (n+1))
    (t : ℝ) (d : ℕ) :
    ∑ τ ∈ level n d, mode u x y t τ = term u x y d t := by
  rw [term,block,Finset.sum_mul]
  exact Finset.sum_congr rfl fun τ hτ => by rw [mode,(mem_level τ d).mp hτ];ring

theorem diag_summable (u : Shape (n+1)) (hx : Simplex x) (ht : 0 < t) :
    Summable (mode u x x t) := by
  have hp : 0 ≤ mode u x x t := by
    intro τ
    change 0 ≤ _
    rw [mode,mul_assoc]
    exact mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)
  have he (τ : Index n) : ∃! d : ℕ, τ ∈ (level n d : Set (Index n)) := by
    simp only [Finset.mem_coe,mem_level]
    exact ⟨_,rfl,fun _ h => h.symm⟩
  apply (summable_partition hp he).mpr
  refine ⟨fun _ => Summable.of_finite,?_⟩
  have hl (d : ℕ) : (∑' i : (level n d : Set (Index n)), mode u x x t i) = term u x x d t :=
    ((level n d).tsum_subtype (mode u x x t)).trans (level_sum u t d)
  simp_rw [hl]
  exact term_summable u hx hx ht

theorem absolute (u : Shape (n+1)) (hx : Simplex x) (hy : Simplex y)
    (ht : 0 < t) : Summable (mode u x y t) := by
  apply Summable.of_norm_bounded ((diag_summable u hx ht).add (diag_summable u hy ht))
  intro τ
  simp only [mode,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  nlinarith [sq_nonneg (|normalized u τ x| - |normalized u τ y|),
    sq_abs (normalized u τ x),sq_abs (normalized u τ y)]

theorem transition_series (u : Shape (n+1)) (hx : Simplex x) (hy : Simplex y)
    (ht : 0 < t) : HasSum (mode u x y t) (transition u x y t) := by
  have H := ((absolute u hx hy ht).hasSum.tsum_fiberwise degree).tsum_eq
  have he (d : ℕ) : degree (n := n) ⁻¹' {d} = (level n d : Set (Index n)) := by
    ext τ
    simp
  have hl (d : ℕ) : (∑' i : degree (n := n) ⁻¹' {d}, mode u x y t i) = term u x y d t := by
    rw [he d]
    exact ((level n d).tsum_subtype (mode u x y t)).trans (level_sum u t d)
  simp_rw [hl] at H
  unfold transition
  rw [H]
  exact (absolute u hx hy ht).hasSum

end FlagAreas.SimplexJacobi
