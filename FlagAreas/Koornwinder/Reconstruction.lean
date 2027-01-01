module

public import FlagAreas.Koornwinder.Moments

/-! Reconstruction on all monomial tests by induction on the dimension. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.Koornwinder

open FlagAreas.Jacobi

variable {n d m k : ℕ}

def summand (u : Coord (n+1)) (τ : Index n) (p : Index (n+1)) (x : Coord (n+1)) :=
  raw u τ x / normSq u τ * coefficient u τ p

theorem summand_zero (u : Coord (n+1)) (τ : Index n) (p : Index (n+1)) (x : Coord (n+1))
    (h : degree p < degree τ) : summand u τ p x = 0 := by
  rw [summand,coefficient_zero _ _ _ h,mul_zero]

theorem summand_step (u : Coord (n+2)) (τ : Index n) (p : Index (n+2))
    (z : ℝ) {x : Coord (n+1)} (hx : Simplex x) (h : degree τ ≤ degree (rest p)) (m : ℕ) :
    summand u (join m τ) p (splitPoint (z,x)) =
      (jac (first u) (shift u (degree τ)) m z / sqNorm (first u) (shift u (degree τ)) m *
        test (first u) (shift u (degree τ)) m (fun w => w^(p 0) * (1-w)^(degree (rest p)-degree τ))) *
      ((1-z)^degree τ * summand (rest u) τ (rest p) x) := by
  rw [summand,raw_split _ _ _ hx,normSq,coefficient_step,scalar_eq _ _ _ (by simpa using h)]
  simp only [line,rest_join,join_zero,summand]
  have h₁ := beta_pos (first_pos u) (last_pos u)
  have h₂ := sqNorm_pos (first_pos u) (shift_pos u (degree τ)) m
  have h₃ := normSq_pos (rest u) τ
  field_simp

theorem sum_head (u : Coord (n+2)) (τ : Index n) (p : Index (n+2))
    (z : ℝ) {x : Coord (n+1)} (hx : Simplex x) (hd : degree p ≤ d) :
    ∑ m ∈ Finset.range (d-degree τ+1), summand u (join m τ) p (splitPoint (z,x)) =
      z^(p 0) * (1-z)^degree (rest p) * summand (rest u) τ (rest p) x := by
  rw [degree_cons] at hd
  rcases le_or_gt (degree τ) (degree (rest p)) with h|h
  · simp_rw [summand_step u τ p z hx h,← Finset.sum_mul]
    have H := recover_mixed (first_pos u) (shift_pos u (degree τ))
      (show p 0 + (degree (rest p)-degree τ) ≤ d-degree τ by omega) z
    unfold evaluate at H
    rw [H]
    rw [← mul_assoc, mul_assoc (z ^ p 0),← pow_add,Nat.sub_add_cancel h]
  · rw [summand_zero _ _ _ _ h,mul_zero]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [summand,coefficient_step,rest_join,coefficient_zero _ _ _ h,mul_zero,mul_zero]

theorem exists_split {y : Coord (n+2)} (hy : inside y) :
    ∃ z : ℝ, ∃ x : Coord (n+1), inside x ∧ y = splitPoint (z,x) := by
  let c := ∑ j, rest y j
  have hc : 0 < c := Finset.sum_pos (fun j _ => hy.1 j.succ) Finset.univ_nonempty
  have he : c = 1-y 0 := by
    have H := hy.2
    rw [Fin.sum_univ_succ] at H
    exact eq_sub_of_add_eq' H
  refine ⟨y 0,fun j => rest y j / c,⟨fun j => div_pos (hy.1 j.succ) hc,?_⟩,?_⟩
  · rw [← Finset.sum_div]
    exact div_self hc.ne'
  · funext j
    cases j using Fin.cases
    · rfl
    · simp [splitPoint,← he,mul_div_cancel₀ _ hc.ne',rest]

theorem reconstruction (u : Coord (n+1)) (p : Index (n+1))
    {x : Coord (n+1)} (hx : inside x) (hd : degree p ≤ d) :
    ∑ τ ∈ indices n d, summand u τ p x = power p x := by
  induction n with
  | zero =>
    have H (y : Coord 1) (hy : Simplex y) : power p y = 1 := by
      have h := hy.2
      simp only [Fin.sum_univ_one] at h
      simp [power,h]
    have he : coefficient u 0 p = 1 := by
      rw [coefficient,← avg_one u]
      exact integral_congr_ae ((support u).mono fun y hy => by simp only [H y hy,raw,mul_one])
    simp only [indices,Finset.sum_singleton,summand,he,H x hx.simplex,normSq,raw,div_one,mul_one]
  | succ n ih =>
    obtain ⟨z,y,hy,rfl⟩ := exists_split hx
    rw [sum_indices,power_split]
    simp_rw [sum_head u _ p z hy.simplex hd,← Finset.mul_sum]
    rw [ih _ _ hy (by rw [degree_cons] at hd;omega)]

end FlagAreas.Koornwinder
