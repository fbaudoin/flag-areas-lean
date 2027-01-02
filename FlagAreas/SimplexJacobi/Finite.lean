module

public import FlagAreas.SimplexJacobi.Series

/-! Finite positive approximants converge to the spectral series. -/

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

theorem block_zero (u : Shape (n+1)) (hx : Simplex x) (hy : Simplex y) :
    block u x y 0 = 1 := by
  simpa [kernel,draw,power,mass_zero] using blocks u hx hy 0

def finite (u : Shape (n+1)) (x y : Coord (n+1)) (d : ℕ) (t : ℝ) :=
  ∑ i ∈ Finset.range (d+1), factor (sum u) d i * term u x y i t

theorem finite_zero (u : Shape (n+1)) (hx : Simplex x) (hy : Simplex y) (t : ℝ) :
    finite u x y 0 t = 1 := by
  simp [finite,term,block_zero u hx hy,loss]

theorem finite_initial (u : Shape (n+1)) (hx : Simplex x) (hy : Simplex y) (d : ℕ) :
    finite u x y d 0 = kernel u d x y := by
  simpa [finite,term] using blocks u hx hy d

theorem finite_extra (u : Shape (n+1)) (x y : Coord (n+1)) (d : ℕ) (t : ℝ) :
    finite u x y d t = ∑ i ∈ Finset.range (d+1+1),
      factor (sum u) d i * term u x y i t := by
  rw [Finset.sum_range_succ,factor_vanish _ (Nat.lt_succ_self _),zero_mul,add_zero]
  rfl

theorem finite_cascade (u : Shape (n+1)) (x y : Coord (n+1))  :
    Cascade (loss u) (finite u x y) := by
  intro d t _
  let a := sum u
  have he (i : ℕ) : HasDerivWithinAt (fun s => factor a (d+1) i * term u x y i s)
      (loss u (d+1) * (factor a d i * term u x y i t - factor a (d+1) i * term u x y i t))
      (Ici 0) t := by
    have H := factor_step u d i
    change loss u (d+1) * factor a d i =
      (loss u (d+1) - loss u i) * factor a (d+1) i at H
    convert (((((hasDerivAt_id' t).const_mul (-loss u i)).exp.const_mul
      (block u x y i)).const_mul (factor a (d+1) i)).hasDerivWithinAt) using 1
    · rfl
    unfold term
    linear_combination (block u x y i * Real.exp (-loss u i * t)) * H
  rw [finite_extra u x y d t]
  unfold finite
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  exact HasDerivWithinAt.fun_sum fun i _ => he i

theorem finite_limit (u : Shape (n+1)) (hx : Simplex x) (hy : Simplex y)
    (ht : 0 < t) : Tendsto (fun d => finite u x y d t) atTop (𝓝 (transition u x y t)) := by
  let a := sum u
  let f (d i : ℕ) := factor a d i * term u x y i t
  have he (d : ℕ) : finite u x y d t = ∑' i, f d i := by
    refine (tsum_eq_sum (s := Finset.range (d+1)) ?_).symm
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [factor_vanish _ (show d < i by omega),zero_mul]
  simp_rw [he]
  refine tendsto_tsum_of_dominated_convergence (f := f) (term_summable u hx hy ht).norm ?_ ?_
  · intro i
    simpa [f] using (factor_limit a i).mul_const (term u x y i t)
  filter_upwards with d i
  unfold f
  rw [norm_mul]
  have h : 0 ≤ factor a d i := factor_nonneg u d i
  rw [Real.norm_eq_abs, abs_of_nonneg h]
  exact mul_le_of_le_one_left (norm_nonneg _) (factor_le u d i)

end FlagAreas.SimplexJacobi
