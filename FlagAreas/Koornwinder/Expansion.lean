module

public import FlagAreas.Koornwinder.Projection
public import FlagAreas.Koornwinder.Constant

/-! The kernel expansion of §2.2, with unconditional summation over all multi-indices. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.Koornwinder

open FlagAreas.Jacobi

variable {n d m k : ℕ}

variable {u x y : Coord (n+1)} {t : ℝ}

def mode (u x y : Coord (n+1)) (t : ℝ) (τ : Index n) :=
  Real.exp (-loss u (degree τ) * t) * normalized u τ x * normalized u τ y

theorem level_sum (hn : 0 < n) (u : Coord (n+1)) (hx : Simplex x) (hy : Simplex y)
    (t : ℝ) (d : ℕ) :
    ∑ τ ∈ level n d, mode u x y t τ = term u x y d t := by
  rw [Spectral.term,addition hn u hx hy,Finset.sum_mul]
  exact Finset.sum_congr rfl fun τ hτ => by rw [mode,(mem_level τ d).mp hτ];ring

theorem diagonal (hn : 0 < n) (u : Coord (n+1)) (hx : Simplex x) (ht : 0 < t) :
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
  have hl (d : ℕ) : (∑' i : (level n d : Set (Index n)), mode u x x t i) = Spectral.term u x x d t :=
    ((level n d).tsum_subtype (mode u x x t)).trans (level_sum hn u hx hx t d)
  simp_rw [hl]
  exact term_summable u (Nat.succ_pos n) hx hx ht

theorem absolute (hn : 0 < n) (u : Coord (n+1)) (hx : Simplex x) (hy : Simplex y)
    (ht : 0 < t) : Summable (mode u x y t) := by
  apply Summable.of_norm_bounded ((diagonal hn u hx ht).add (diagonal hn u hy ht))
  intro τ
  simp only [mode,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  nlinarith [sq_nonneg (|normalized u τ x| - |normalized u τ y|),
    sq_abs (normalized u τ x),sq_abs (normalized u τ y)]

theorem transition_series (hn : 0 < n) (u : Coord (n+1)) (hx : Simplex x) (hy : Simplex y)
    (ht : 0 < t) : HasSum (mode u x y t) (transition u x y t) := by
  have H := ((absolute hn u hx hy ht).hasSum.tsum_fiberwise degree).tsum_eq
  have he (d : ℕ) : degree (n := n) ⁻¹' {d} = (level n d : Set (Index n)) := by
    ext τ
    simp
  have hl (d : ℕ) : (∑' i : degree (n := n) ⁻¹' {d}, mode u x y t i) = Spectral.term u x y d t := by
    rw [he d]
    exact ((level n d).tsum_subtype (mode u x y t)).trans (level_sum hn u hx hy t d)
  simp_rw [hl] at H
  unfold transition
  rw [H]
  exact (absolute hn u hx hy ht).hasSum

theorem jacobi_expansion {Q : ℝ → ProbabilityMeasure (Coord (n+1))}
    (h : JacobiLaw u x Q) (hn : 0 < n) (hx : Simplex x) (hy : Simplex y)
    (ht : 0 < t) : q u Q t y = ∑' τ : Index n,
      Real.exp (-loss u (degree τ) * t) * normalized u τ x * normalized u τ y := by
  rw [expansion h (Nat.succ_pos n) hx hy ht]
  exact (transition_series hn u hx hy ht).tsum_eq.symm

theorem eigenfunction (hn : 0 < n) (u : Coord (n+1)) (hx : Simplex x)
    (ht : 0 < t) (τ : Index n) :
    ∫ y, transition u x y t * normalized u τ y ∂distLaw u =
      Real.exp (-loss u (degree τ) * t) * normalized u τ x := by
  simp_rw [normalized,← mul_div_assoc,integral_div]
  rw [integrate_series (support u) (Nat.succ_pos n) hx u ht (raw_cont u τ)]
  have he (d : ℕ) : (∫ y, block u x y d * raw u τ y ∂distLaw u) =
      if degree τ = d then raw u τ x else 0 := project_raw hn u τ hx d
  simp_rw [he,ite_mul,zero_mul,tsum_ite_eq']
  ring

end FlagAreas.Koornwinder
