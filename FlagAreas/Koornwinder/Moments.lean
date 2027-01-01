module

public import FlagAreas.Koornwinder.Indices

/-! Moments of monomial tests in the Koornwinder family. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.Koornwinder

open FlagAreas.Jacobi

variable {n d m k : ℕ}

def coefficient (u : Coord (n+1)) (τ : Index n) (p : Index (n+1)) :=
  avg u (fun x => raw u τ x * power p x)

theorem power_split (p : Index (n+1)) (z : ℝ) (x : Coord n) :
    power p (splitPoint (z,x)) = z^(p 0) * (1-z)^degree (rest p) * power (rest p) x := by
  simp only [power,Fin.prod_univ_succ,splitPoint,Fin.cons_zero,Fin.cons_succ,mul_pow,
    Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,degree,rest,Function.comp_apply,mul_assoc]

def scalar (u : Coord (n+2)) (τ : Index (n+1)) (p : Index (n+2)) :=
  pair (first u) (last u) (fun z => line u τ z * (z^(p 0) * (1-z)^degree (rest p)))

theorem coefficient_step (u : Coord (n+2)) (τ : Index (n+1)) (p : Index (n+2)) :
    coefficient u τ p = scalar u τ p / beta (first u) (last u) *
      coefficient (rest u) (rest τ) (rest p) := by
  apply split_avg u (by unfold power;fun_prop)
  intro z x _ hx
  rw [raw_split _ _ _ hx.simplex,power_split]
  ring

theorem scalar_eq (u : Coord (n+2)) (τ : Index (n+1)) (p : Index (n+2))
    (h : degree (rest τ) ≤ degree (rest p)) :
    scalar u τ p = test (first u) (shift u (degree (rest τ))) (τ 0)
      (fun z => z^(p 0) * (1-z)^(degree (rest p) - degree (rest τ))) := by
  rw [scalar,test,shift,← shift_pair]
  congr 1
  funext z
  unfold line shift
  generalize degree (rest p) = d at *
  nth_rw 1 [show d = degree (rest τ) + (d-degree (rest τ)) by omega]
  rw [pow_add]
  ring

theorem coefficient_zero (u : Coord (n+1)) (τ : Index n) (p : Index (n+1))
    (h : degree p < degree τ) : coefficient u τ p = 0 := by
  induction n with
  | zero => simp [degree] at h
  | succ n ih =>
    rw [coefficient_step]
    rcases lt_or_ge (degree (rest p)) (degree (rest τ)) with he|he
    · rw [ih _ _ _ he,mul_zero]
    rw [degree_cons p,degree_cons τ] at h
    rw [scalar_eq _ _ _ he,vanish_mixed (first_pos _) (shift_pos _ _) (by omega),zero_div,zero_mul]

end FlagAreas.Koornwinder
