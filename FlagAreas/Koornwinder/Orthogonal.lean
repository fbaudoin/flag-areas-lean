module

public import FlagAreas.Koornwinder.Family

/-! Orthonormality by successive beta integration. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.Koornwinder

open FlagAreas.Jacobi

variable {n d m k : ℕ}

theorem coord_ext (τ σ : Index (n+1)) (h : rest τ = rest σ) (h0 : τ 0 = σ 0) : τ = σ := by
  funext j
  cases j using Fin.cases
  · exact h0
  · exact congrFun h _

theorem shift_pair (a b : ℝ) (l : ℕ) (f : ℝ → ℝ) :
    pair a b (fun z => (1-z)^l * (1-z)^l * f z) = pair a (b+2*l) f := by
  simp_rw [← pow_add,shift_right]
  push_cast
  ring_nf

theorem line_inner (u : Coord (n+2)) (τ σ : Index (n+1)) (he : rest τ = rest σ) :
    pair (first u) (last u) (fun z => line u τ z * line u σ z) =
      if τ = σ then sqNorm (first u) (shift u (degree (rest τ))) (τ 0) else 0 := by
  have H := orthogonal (first_pos u) (shift_pos u (degree (rest τ))) (τ 0) (σ 0)
  simp only [show (τ 0 = σ 0) = (τ = σ) from propext ⟨coord_ext τ σ he,fun h => h ▸ rfl⟩] at H
  rw [← H,test,shift,← shift_pair]
  congr 1
  funext z
  unfold line shift
  rw [he]
  ring

theorem avg_one (u : Coord (n+1)) : avg u (fun _ => 1) = 1 := by simp [avg]

theorem inner (u : Coord (n+1)) (τ σ : Index n) :
    avg u (fun x => raw u τ x * raw u σ x) = if τ = σ then normSq u τ else 0 := by
  induction n with
  | zero =>
    rw [ite_eq_left (Subsingleton.elim τ σ)]
    simp [raw,normSq,avg_one]
  | succ n ih =>
    rw [split_avg u (by fun_prop) (fun z => line u τ z * line u σ z)
      (fun x => raw (rest u) (rest τ) x * raw (rest u) (rest σ) x)
      (by intro z x _ hx;rw [raw_split _ _ _ hx.simplex,raw_split _ _ _ hx.simplex];ring),ih]
    by_cases h : rest τ = rest σ
    · rw [ite_eq_left h,line_inner u τ σ h]
      split
      · rfl
      · rw [zero_div,zero_mul]
    · have h' : τ ≠ σ := fun e => h (e ▸ rfl)
      rw [ite_eq_right h,ite_eq_right h',mul_zero]

theorem orthonormal (u : Coord (n+1)) (τ σ : Index n) :
    avg u (fun x => normalized u τ x * normalized u σ x) = if τ = σ then 1 else 0 := by
  have H := inner u τ σ
  unfold normalized avg
  simp_rw [div_mul_div_comm,integral_div]
  unfold avg at H
  rw [H]
  split
  · subst σ
    rw [Real.mul_self_sqrt (normSq_pos u τ).le,div_self (normSq_pos u τ).ne']
  · rw [zero_div]

end FlagAreas.Koornwinder
