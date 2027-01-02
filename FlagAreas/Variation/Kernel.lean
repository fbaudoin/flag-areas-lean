module

public import FlagAreas.Variation.Polar
public import FlagAreas.Gaussian.Whole

/-! Null directions of the horizontal angular covariance on the open simplex. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Variation

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {M : Mesh T} {r : Fin n} [IsProbabilityMeasure P]


open Gaussian Endpoint

def edgeSquare (x u : Coord n) (i j : Fin n) :=
  (x i * u j + x j * u i)^2 / (x i * x j)

theorem squares {x : Coord n} (hx : ∀ i, 0 < x i) (hs : ∑ i, x i = 1) (u : Coord n) :
    quadratic (cov 0 x) u = pairs (edgeSquare x u) := by
  let g (i j : Fin n) := (x i / x j) * (u j * u j) + u j * u i
  have he : edgeSquare x u = fun i j => g i j + g j i := by
    funext i j
    unfold edgeSquare g
    have hi := (hx i).ne'
    have hj := (hx j).ne'
    field_simp
    ring
  rw [he,pairs_swap]
  unfold quadratic
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [g,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_div,simplex_erase hs]
  congr 1
  · simp [cov,jointData]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [cov,jointData,(Finset.mem_erase.mp hi).1.symm]

theorem edge_nonneg {x : Coord n} (hx : ∀ i, 0 < x i) (u : Coord n) (i j : Fin n) :
    0 ≤ edgeSquare x u i j := div_nonneg (sq_nonneg _) (mul_pos (hx i) (hx j)).le

theorem horizontal_nonneg {x : Coord n} (hx : ∀ i, 0 < x i) (hs : ∑ i, x i = 1)
    (u : Coord n) : 0 ≤ quadratic (cov 0 x) u := by
  rw [squares hx hs]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    ite_nonneg (edge_nonneg hx u i j) le_rfl

theorem null_edge {x u : Coord n} (hx : ∀ i, 0 < x i) (hs : ∑ i, x i = 1)
    (h : quadratic (cov 0 x) u = 0) {i j : Fin n} (hij : i < j) :
    x i * u j + x j * u i = 0 := by
  rw [squares hx hs,pairs] at h
  have he (l k : Fin n) : 0 ≤ if l < k then edgeSquare x u l k else 0 := by
    split
    · exact edge_nonneg hx u l k
    exact le_rfl
  have hl := (Finset.sum_eq_zero_iff_of_nonneg
    (fun l _ => Finset.sum_nonneg fun k _ => he l k)).mp h i (Finset.mem_univ _)
  have hk := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => he i k)).mp hl j (Finset.mem_univ _)
  rw [ite_eq_left hij,edgeSquare,div_eq_zero_iff] at hk
  exact sq_eq_zero_iff.mp (hk.resolve_right (mul_pos (hx i) (hx j)).ne')


theorem null_weights {x u : Coord n} (hx : ∀ i, 0 < x i) (hs : ∑ i, x i = 1)
    (h : quadratic (cov 0 x) u = 0) (i : Fin n) :
    x i * ∑ j, |u j| = |u i| := by
  have K {j k : Fin n} (hjk : j < k) : x j * |u k| = x k * |u j| := by
    have H := congrArg abs (eq_neg_of_add_eq_zero_left (null_edge hx hs h hjk))
    simpa only [abs_neg,abs_mul,abs_of_pos (hx j),abs_of_pos (hx k)] using H
  rw [Finset.mul_sum]
  calc
    _ = ∑ j, x j * |u i| := Finset.sum_congr rfl fun j _ => by
      rcases lt_trichotomy i j with hij|hij|hij
      · exact K hij
      · rw [hij]
      exact (K hij).symm
    _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

theorem null_unique {x y u : Coord n} (hu : u ≠ 0)
    (hx : ∀ i, 0 < x i) (hs : ∑ i, x i = 1)
    (hy : ∀ i, 0 < y i) (ht : ∑ i, y i = 1)
    (h : quadratic (cov 0 x) u = 0) (g : quadratic (cov 0 y) u = 0) :
    x = y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  have hm : 0 < ∑ j, |u j| := Finset.sum_pos' (fun j _ => abs_nonneg _)
    ⟨i,Finset.mem_univ _,abs_pos.mpr hi⟩
  exact funext fun j => mul_right_cancel₀ hm.ne'
    ((null_weights hx hs h j).trans (null_weights hy ht g j).symm)

end FlagAreas.Variation
