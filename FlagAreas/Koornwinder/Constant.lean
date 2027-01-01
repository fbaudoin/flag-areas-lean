module

public import FlagAreas.Koornwinder.Orthogonal

/-! The product normalization constant in §2.2. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.Koornwinder

open FlagAreas.Jacobi

variable {n d m k : ℕ}

def multiplier : {n : ℕ} → Coord (n+1) → Index n → ℝ
  | 0, _, _ => 1
  | _+1, u, τ => scale (first u) (shift u (degree (rest τ))) (τ 0) *
      multiplier (rest u) (rest τ)

def numerator : {n : ℕ} → Coord (n+1) → Index n → ℝ
  | 0, _, _ => 1
  | _+1, u, τ => normFactor (first u) (shift u (degree (rest τ))) (τ 0) *
      numerator (rest u) (rest τ)

def constant (u : Coord (n+1)) (τ : Index n) :=
  numerator u τ / rising (total (params u)) (2*degree τ)

theorem multiplier_pos (u : Coord (n+1)) (τ : Index n) : 0 < multiplier u τ := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos (scale_pos (first_pos u) (shift_pos u _) _) (ih _ _)

theorem constant_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (l m : ℕ) (c : ℝ) :
    scale a (b+2*l) m ^ 2 * (sqNorm a (b+2*l) m / beta a b) * (c / rising b (2*l)) =
      normFactor a (b+2*l) m * c / rising (a+b) (2*(m+l)) := by
  have he : beta a (b+2*l) = beta a b * rising b (2*l) / rising (a+b) (2*l) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,beta_symm b a,add_comm b a] using
      (beta_symm a (b+↑(2*l : ℕ))).trans (beta_rising hb ha (2*l))
  have hs : rising (a+b) (2*(m+l)) = rising (a+b) (2*l) * rising (a+(b+2*l)) (2*m) := by
    rw [show 2*(m+l) = 2*l+2*m by omega,rising_sum]
    push_cast
    rw [add_assoc]
  rw [← mul_div_assoc _ _ (beta a b),scaled_norm ha (by positivity),he,hs]
  have h := beta_pos ha hb
  have h₁ := rising_pos hb (2*l)
  have h₂ := rising_pos (add_pos ha hb) (2*l)
  have h₃ := rising_pos (show 0 < a+(b+2*l) by positivity) (2*m)
  field_simp

theorem constant_eq (u : Coord (n+1)) (τ : Index n) :
    constant u τ = multiplier u τ ^ 2 * normSq u τ := by
  induction n with
  | zero => simp [constant,numerator,degree,rising,multiplier,normSq]
  | succ n ih =>
    rw [multiplier,normSq,mul_pow,mul_mul_mul_comm,← ih,constant,constant,
      numerator,degree_cons,total_eq]
    exact (constant_step (first_pos u) (last_pos u) _ _ _).symm

theorem constant_pos (u : Coord (n+1)) (τ : Index n) : 0 < constant u τ := by
  rw [constant_eq]
  exact mul_pos (pow_pos (multiplier_pos u τ) _) (normSq_pos u τ)

def product (u : Coord (n+1)) (τ : Index n) (x : Coord (n+1)) :=
  multiplier u τ * raw u τ x

theorem product_step (u : Coord (n+2)) (τ : Index (n+1)) (z : ℝ)
    {x : Coord (n+1)} (hx : Simplex x) :
    product u τ (splitPoint (z,x)) = shiftedJacobi (first u) (shift u (degree (rest τ)))
      (τ 0) z * (1-z)^degree (rest τ) * product (rest u) (rest τ) x := by
  rw [product,multiplier,raw_split _ _ _ hx,product,line,shiftedJacobi]
  ring

theorem normalized_eq (u : Coord (n+1)) (τ : Index n) (x : Coord (n+1)) :
    normalized u τ x = product u τ x / Real.sqrt (constant u τ) := by
  rw [constant_eq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (multiplier_pos u τ).le,
    product,mul_div_mul_left _ _ (multiplier_pos u τ).ne']
  rfl

end FlagAreas.Koornwinder
