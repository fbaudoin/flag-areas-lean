module

public import FlagAreas.Eigenfunction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two noises on each unordered pair in §§3.3 and 4.2.
Each pair occurs once. The sign at its smaller endpoint distinguishes
the antisymmetric radial driver from the symmetric angular driver. -/

@[expose] public noncomputable section

namespace FlagAreas

variable {n : ℕ}

def pairs {R : Type*} [AddCommMonoid R] (f : Fin n → Fin n → R) : R :=
  ∑ i, ∑ j, if i < j then f i j else 0

def edge (ε : ℝ) (g : Fin n → Fin n → ℝ) (i j k : Fin n) : ℝ :=
  (if j = k then g i j else 0) + (if i = k then ε * g j i else 0)

theorem pairs_swap {R : Type*} [AddCommMonoid R] (g : Fin n → Fin n → R) :
    pairs (fun i j => g i j + g j i) = ∑ j, ∑ i ∈ Finset.univ.erase j, g i j := by
  unfold pairs
  simp only [ite_add_zero, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if i < j then g i j else 0), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.filter_ne']
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt, h.ne]
  · simp [h]
  · simp [h, h.not_gt, h.ne.symm]

theorem edge_covariance (ε : ℝ) (he : ε ^ 2 = 1) (g : Fin n → Fin n → ℝ) (k l : Fin n) :
    pairs (fun i j => edge ε g i j k * edge ε g i j l) =
      if k = l then ∑ i ∈ Finset.univ.erase k, (g i k)^2 else ε * g l k * g k l := by
  let term (i j : Fin n) := if j = k then
      g i j * ((if j = l then g i j else 0) + (if i = l then ε * g j i else 0)) else 0
  have H (i j : Fin n) :
      edge ε g i j k * edge ε g i j l = term i j + term j i := by
    unfold edge term
    split_ifs <;> ring_nf <;> rw [he] <;> ring
  simp_rw [H]
  rw [pairs_swap, Finset.sum_eq_single k]
  · by_cases h : k = l
    · subst l
      rw [ite_eq_left rfl]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [term, (Finset.mem_erase.mp hi).1, sq]
    · rw [ite_eq_right h, Finset.sum_eq_single l]
      · simp [term, h]; ring
      · intro i _ hi
        simp [term, h, hi]
      · simp [Ne.symm h]
  · intro j _ hj
    simp [term, hj]
  · simp

def radialNoise (x : Coord n) :=
  edge (-1) (fun i j => 2 * Real.sqrt (x i) * Real.sqrt (x j))

def angularNoise (x : Coord n) :=
  edge 1 (fun i j => Real.sqrt (x i) / Real.sqrt (x j))

theorem simplex_erase {x : Coord n} (hs : ∑ i, x i = 1) (j : Fin n) :
    ∑ i ∈ Finset.univ.erase j, x i = 1 - x j := by
  exact eq_sub_iff_add_eq.mpr ((Finset.sum_erase_add _ _ (Finset.mem_univ j)).trans hs)

theorem radial_covariance {x : Coord n} (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (j k : Fin n) :
    pairs (fun i l => radialNoise x i l j * radialNoise x i l k) =
      if j = k then 4 * x j * (1 - x j) else -4 * x j * x k := by
  rw [radialNoise, edge_covariance _ (by norm_num)]
  split
  · rw [← simplex_erase hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (hx j), Real.sq_sqrt (hx i)]
    ring
  · rw [show -4 * x j * x k = -4 * Real.sqrt (x j)^2 * Real.sqrt (x k)^2 by
          rw [Real.sq_sqrt (hx j), Real.sq_sqrt (hx k)]]
    ring

theorem angular_covariance {x : Coord n} (hx : ∀ i, 0 < x i) (hs : ∑ i, x i = 1)
    (j k : Fin n) :
    pairs (fun i l => angularNoise x i l j * angularNoise x i l k) =
      if j = k then (1 - x j) / x j else 1 := by
  rw [angularNoise, edge_covariance _ (by norm_num)]
  split
  · rw [← simplex_erase hs, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, Real.sq_sqrt (hx j).le, Real.sq_sqrt (hx i).le]
  · have hj := (Real.sqrt_pos.mpr (hx j)).ne'
    have hk := (Real.sqrt_pos.mpr (hx k)).ne'
    field_simp

theorem radial_conservative (x : Coord n) (i j : Fin n) :
    ∑ k, radialNoise x i j k = 0 := by
  simp [radialNoise, edge, Finset.sum_add_distrib]
  ring

theorem radial_drift_conservative {x : Coord n} (hs : ∑ i, x i = 1) :
    ∑ j, 2 * (1 - (n : ℝ) * x j) = 0 := by
  simp [← Finset.mul_sum, Finset.sum_sub_distrib, hs]

end FlagAreas
