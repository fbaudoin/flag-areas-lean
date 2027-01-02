module

public import FlagAreas.SimplexJacobi.Family
public import FlagAreas.Koornwinder.Reconstruction
public import FlagAreas.Koornwinder.Constant

/-! Polynomial reconstruction for arbitrary positive shape parameters. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}


open FlagAreas.Koornwinder (join join_zero rest_join indices mem_indices sum_indices
  power_split exists_split coord_ext shift_pair constant_step)
def coefficient (u : Shape (n+1)) (τ : Index n) (p : Index (n+1)) :=
  avg u (fun x => raw u τ x * power p x)

def scalar (u : Shape (n+2)) (τ : Index (n+1)) (p : Index (n+2)) :=
  pair (first u) (last u) (fun z => line u τ z * (z^(p 0) * (1-z)^degree (rest p)))

theorem coefficient_step (u : Shape (n+2)) (τ : Index (n+1)) (p : Index (n+2)) :
    coefficient u τ p = scalar u τ p / beta (first u) (last u) *
      coefficient (rest u) (rest τ) (rest p) := by
  apply split_avg u (by unfold power;fun_prop)
  intro z x _ hx
  rw [raw_split _ _ _ hx.simplex,power_split]
  ring

theorem scalar_eq (u : Shape (n+2)) (τ : Index (n+1)) (p : Index (n+2))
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

theorem coefficient_zero (u : Shape (n+1)) (τ : Index n) (p : Index (n+1))
    (h : degree p < degree τ) : coefficient u τ p = 0 := by
  induction n with
  | zero => simp [degree] at h
  | succ n ih =>
    rw [coefficient_step]
    rcases lt_or_ge (degree (rest p)) (degree (rest τ)) with he|he
    · rw [ih _ _ _ he,mul_zero]
    rw [degree_cons p,degree_cons τ] at h
    rw [scalar_eq _ _ _ he,vanish_mixed (first_pos _) (shift_pos _ _) (by omega),zero_div,zero_mul]

def summand (u : Shape (n+1)) (τ : Index n) (p : Index (n+1)) (x : Coord (n+1)) :=
  raw u τ x / normSq u τ * coefficient u τ p

theorem summand_zero (u : Shape (n+1)) (τ : Index n) (p : Index (n+1)) (x : Coord (n+1))
    (h : degree p < degree τ) : summand u τ p x = 0 := by
  rw [summand,coefficient_zero _ _ _ h,mul_zero]

theorem summand_step (u : Shape (n+2)) (τ : Index n) (p : Index (n+2))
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

theorem sum_head (u : Shape (n+2)) (τ : Index n) (p : Index (n+2))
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

theorem reconstruction (u : Shape (n+1)) (p : Index (n+1))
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

end FlagAreas.SimplexJacobi
