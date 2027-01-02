module

public import FlagAreas.JacobiProcess.Moments

/-! Generator inequalities for the second and fourth powers of a coordinate increment. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.JacobiProcess

open FlagAreas.Koornwinder (rest)
open SimplexJacobi (Shape)
variable {n : ℕ} {u : Shape (n+1)} {x y : Coord (n+1)} {t s : ℝ}


open SimplexJacobi (partialAt generator)
variable {a : ℝ} {i : Fin (n+1)}

def delta (i : Fin n) (a : ℝ) (m : ℕ) (x : Coord n) := (x i - a)^m

theorem delta_poly (i : Fin n) (a : ℝ) (m : ℕ) : Poly m (delta i a m) := by
  unfold delta
  simpa only [one_mul] using ((Poly.coord i).sub (Poly.const a)).pow m

theorem partial_delta (i : Fin n) (a : ℝ) (m : ℕ) :
    partialAt i (delta i a m) = fun z => m * (z i - a)^(m-1) := by
  funext z
  simp only [partialAt,delta,Function.update_self]
  simp

theorem partial_other (a : ℝ) (m : ℕ) {i j : Fin n} (h : i ≠ j) :
    partialAt j (delta i a m) = fun _ => 0 := by
  funext z
  simp [partialAt,delta,Function.update_of_ne h]

theorem on_delta (u : Shape n) (i : Fin n) (a : ℝ) (m : ℕ) (x : Coord n) :
    generator u (delta i a m) x =
      x i * (1 - x i) * (m * (↑(m-1) : ℝ) * (x i - a)^(m-1-1)) +
      ((u i).val - SimplexJacobi.sum u * x i) * (m * (x i - a)^(m-1)) := by
  rw [generator,Finset.sum_eq_single i]
  · have hh : partialAt i (delta i a m) = fun z => m * delta i a (m-1) z := partial_delta i a m
    rw [Finset.sum_eq_single i]
    · rw [hh,SimplexJacobi.partial_scale _ (delta_poly i a _),partial_delta]
      unfold delta
      ring
    · intro j _ hj
      rw [hh,SimplexJacobi.partial_scale _ (delta_poly i a _),partial_other a _ (Ne.symm hj)]
      simp
    · simp
  · intro j _ hj
    rw [partial_other a _ (Ne.symm hj)]
    simp [partialAt]
  · simp

def cap (u : Shape n) := 12 + 8 * SimplexJacobi.sum u

theorem cap_pos (u : Shape (n+1)) : 0 < cap u := by
  unfold cap
  linarith [SimplexJacobi.sum_pos u]

theorem drift_bound (u : Shape (n+1)) (i : Fin (n+1)) (hx : Simplex x) :
    |(u i).val - SimplexJacobi.sum u * x i| ≤ 2 * SimplexJacobi.sum u := by
  have H : (u i).val ≤ SimplexJacobi.sum u :=
    Finset.single_le_sum (f := fun j => (u j).val) (fun j _ => (u j).property.le) (Finset.mem_univ _)
  have hp := SimplexJacobi.sum_pos u
  rw [abs_le]
  constructor <;> nlinarith [(u i).property,(hx.1 i).1,(hx.1 i).2]

theorem delta_bound (u : Shape (n+1)) (i : Fin (n+1)) (ha : a ∈ Icc (0:ℝ) 1) (hx : Simplex x) :
    |generator u (delta i a 2) x| ≤ cap u ∧
    |generator u (delta i a 4) x| ≤ cap u * delta i a 2 x := by
  have hb : |x i - a| ≤ 1 := abs_le.mpr ⟨by linarith [ha.2,(hx.1 i).1],by linarith [ha.1,(hx.1 i).2]⟩
  have h := mul_le_mul (drift_bound u i hx) hb (abs_nonneg _) (by have := SimplexJacobi.sum_pos u;positivity)
  rw [← abs_mul,abs_le] at h
  have H : x i * (1-x i) ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hx.1 i).1 (sub_nonneg.mpr (hx.1 i).2),by linarith [(hx.1 i).2,sq_nonneg (x i)]⟩
  norm_num [on_delta,delta,cap]
  constructor
  · rw [abs_le]
    constructor <;> nlinarith [H.1,H.2,SimplexJacobi.sum_pos u]
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right h.1 (sq_nonneg (x i - a)),
    mul_le_mul_of_nonneg_right h.2 (sq_nonneg (x i - a)),
    mul_le_mul_of_nonneg_right H.1 (sq_nonneg (x i - a)),
    mul_le_mul_of_nonneg_right H.2 (sq_nonneg (x i - a))]

end FlagAreas.JacobiProcess
