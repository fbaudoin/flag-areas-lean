module

public import FlagAreas.JacobiProcess.Increment

/-! Polynomial barriers for individual faces of the simplex. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.JacobiProcess

open FlagAreas.Koornwinder (rest)
open SimplexJacobi (Shape)
variable {n : ℕ} {u : Shape (n+1)} {x y : Coord (n+1)} {t s : ℝ}


open SimplexJacobi (generator)
variable {i : Fin (n+1)}

def term (i : Fin n) (k : ℕ) (x : Coord n) := (1-x i)^(k+1) / (k+1:ℝ)

def truncLog (i : Fin n) : ℕ → Coord n → ℝ
  | 0 => fun _ => 0
  | k+1 => fun x => truncLog i k x + term i k x

theorem term_eq (i : Fin n) (k : ℕ) :
    term i k = fun x => ((-1:ℝ)^(k+1) / (k+1:ℝ)) * delta i 1 (k+1) x := by
  funext x
  rw [term,delta,div_mul_eq_mul_div,← mul_pow]
  ring_nf

theorem term_poly (i : Fin n) (k : ℕ) : Poly (k+1) (term i k) := by
  rw [term_eq]
  exact (delta_poly i 1 (k+1)).scale _

theorem trunc_poly (i : Fin n) (k : ℕ) : Poly k (truncLog i k) := by
  induction k with
  | zero => exact Poly.const _
  | succ k ih => exact (ih.mono (Nat.le_succ k)).add (term_poly i k)

theorem term_drift (u : Shape n) (i : Fin n) (k : ℕ) (x : Coord n) :
    generator u (term i k) x = (((k:ℝ)+SimplexJacobi.sum u)*x i - (u i).val)*(1-x i)^k := by
  rw [term_eq,SimplexJacobi.generator_scale _ (delta_poly i 1 _)];simp only [on_delta]
  cases k with
  | zero => norm_num
  | succ k =>
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    rw [show 1-x i = -1*(x i-1) by ring,mul_pow,pow_succ (-1:ℝ) (k+1),pow_succ (x i-1) k]
    field_simp
    ring

theorem trunc_drift (hu : 1 ≤ (u i).val) (hx : Simplex x) (k : ℕ) :
    generator u (truncLog i k) x ≤
      SimplexJacobi.sum u * (1-(1-x i)^k) - k*(1-x i)^k := by
  induction k with
  | zero => simp [truncLog,SimplexJacobi.kills_constants u (Poly.const (d := 0) 0)]
  | succ k ih =>
    rw [truncLog,SimplexJacobi.generator_add u (trunc_poly _ _) (term_poly _ _)]
    simp only [term_drift,
      pow_succ,Nat.cast_succ]
    have h := pow_nonneg (sub_nonneg.mpr (hx.1 i).2) k
    linarith [mul_nonneg (sub_nonneg.mpr hu) h,mul_nonneg (hx.1 i).1 h]

theorem trunc_nonneg (i : Fin (n+1)) (hx : Simplex x) (k : ℕ) :
    0 ≤ truncLog i k x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact add_nonneg ih (div_nonneg (pow_nonneg (sub_nonneg.mpr (hx.1 i).2) _) (by positivity))

theorem trunc_bound (i : Fin (n+1)) (hx : Simplex x) (k : ℕ) :
    x i * truncLog i k x ≤ 1 - (1-x i)^k := by
  induction k with
  | zero => simp [truncLog]
  | succ k ih =>
    have h := pow_nonneg (sub_nonneg.mpr (hx.1 i).2) k
    have H : term i k x ≤ (1-x i)^k := by
      rw [term,div_le_iff₀ (by positivity : 0 < (k:ℝ)+1),pow_succ]
      exact mul_le_mul_of_nonneg_left (by linarith [(hx.1 i).1,Nat.cast_nonneg (α := ℝ) k]) h
    rw [truncLog,pow_succ]
    linarith [mul_le_mul_of_nonneg_left H (hx.1 i).1]

theorem trunc_zero (he : x i = 0) (k : ℕ) :
    Real.log ((k:ℝ)+1) ≤ truncLog i k x := by
  induction k with
  | zero => simp [truncLog]
  | succ k ih =>
    have H := Real.log_le_sub_one_of_pos
      (show 0 < ((k:ℝ)+1+1)/(k+1:ℝ) by positivity)
    rw [Real.log_div (by positivity) (by positivity),add_div,div_self (by positivity)] at H
    simp only [truncLog,term,he,sub_zero,one_pow,Nat.cast_succ]
    linarith

theorem drift_le (hu : 1 ≤ (u i).val) (hx : Simplex x) (k : ℕ) :
    generator u (truncLog i k) x ≤ SimplexJacobi.sum u := by
  have h := pow_nonneg (sub_nonneg.mpr (hx.1 i).2) k
  apply (trunc_drift hu hx k).trans
  linarith [mul_nonneg (SimplexJacobi.sum_pos u).le h,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h]
end FlagAreas.JacobiProcess
