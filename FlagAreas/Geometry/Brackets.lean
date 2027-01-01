module

public import FlagAreas.Geometry.Metric
import Mathlib.Tactic.Linarith

/-! Quadratic variations from the trace-orthonormal directions of §3.1.
All identities here concern the noise coefficients at a fixed frame. -/

open Matrix Complex
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Geometry

variable {n : ℕ}

abbrev Row (n : ℕ) := Fin n → ℂ

/-- Effect on column j of right multiplication by a matrix. -/
def entry (v : Row n) (j : Fin n) : Mat n →ₗ[ℂ] ℂ where
  toFun M := ∑ s, v s * M s j
  map_add' A B := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' z A := by simp [Finset.mul_sum, mul_left_comm]

theorem entry_single (v : Row n) (j i l : Fin n) :
    entry v j (single i l 1) = if l = j then v i else 0 := by
  simp [entry, Matrix.single_apply, ite_and]

private theorem pair_contraction (F G : Mat n →ₗ[ℂ] ℂ) (i l : Fin n) :
    F (direction i l) * G (direction i l) + F (direction l i) * G (direction l i) =
      -2 * (F (single i l 1) * G (single l i 1) + F (single l i 1) * G (single i l 1)) := by
  have si (a b : Fin n) (z : ℂ) : single a b z = z • single a b 1 := by
    simp [Matrix.smul_single]
  have h (a b : Fin n) (hab : a < b) :
      F (direction a b) * G (direction a b) + F (direction b a) * G (direction b a) =
        -2 * (F (single a b 1) * G (single b a 1) + F (single b a 1) * G (single a b 1)) := by
    simp only [direction, hab, hab.not_gt, ite_true, ite_false, realDir, imagDir,
      si a b I, si b a I, map_add, map_sub, map_smul, smul_eq_mul]
    ring_nf
    rw [I_sq]
    ring
  rcases lt_trichotomy i l with hil | hil | hil
  · exact h i l hil
  · subst l
    have H : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by
      rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    simp only [direction, lt_self_iff_false, ite_false, vertical, si i i (↑(Real.sqrt 2) * I),
      map_smul, smul_eq_mul]
    ring_nf
    rw [I_sq, H]
    ring
  · rw [add_comm, h l i hil, add_comm]

theorem trace_contraction (F G : Mat n →ₗ[ℂ] ℂ) :
    ∑ i, ∑ l, F (direction i l) * G (direction i l) =
      -2 * ∑ i, ∑ l, F (single i l 1) * G (single l i 1) := by
  have twice (f : Fin n → Fin n → ℂ) :
      (∑ i, ∑ l, (f i l + f l i)) = 2 * ∑ i, ∑ l, f i l := by
    simp only [Finset.sum_add_distrib, two_mul]
    congr 1
    exact Finset.sum_comm
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  rw [← twice (fun i l => F (direction i l) * G (direction i l)), mul_left_comm,
    ← twice (fun i l => F (single i l 1) * G (single l i 1))]
  simp_rw [pair_contraction, ← Finset.mul_sum]

def noise (v : Row n) (j i l : Fin n) := entry v j (direction i l)

theorem noise_mul (v w : Row n) (j k : Fin n) :
    ∑ i, ∑ l, noise v j i l * noise w k i l = -2 * (v k * w j) := by
  unfold noise
  rw [trace_contraction]
  simp [entry_single]

theorem basis_cov (i j k l : Fin n) :
    ∑ a, ∑ b, direction a b i j * direction a b k l =
      if i = l ∧ k = j then -2 else 0 := by
  by_cases hi : i = l <;> by_cases hj : k = j <;>
    simpa [hi, hj, eq_comm, noise, entry, Pi.single_apply, ite_and] using
    noise_mul (Pi.single i 1) (Pi.single k 1) j l

def dualEntry (w : Row n) (k : Fin n) : Mat n →ₗ[ℂ] ℂ where
  toFun M := -∑ s, conj (w s) * M k s
  map_add' A B := by simp [mul_add, Finset.sum_add_distrib, add_comm]
  map_smul' z A := by simp [Finset.mul_sum, mul_left_comm]

theorem dualEntry_single (w : Row n) (k i l : Fin n) :
    dualEntry w k (single i l 1) = if i = k then -conj (w l) else 0 := by
  by_cases hi : i = k <;> simp [dualEntry, Matrix.single_apply, hi]

theorem dualEntry_direction (w : Row n) (k i l : Fin n) :
    dualEntry w k (direction i l) = conj (noise w k i l) := by
  simp only [dualEntry, LinearMap.coe_mk, AddHom.coe_mk, noise, entry, map_sum,
    map_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [(direction_skew i l).entry s k, mul_neg, neg_neg]

theorem noise_mul_conj (v w : Row n) (j k : Fin n) :
    ∑ i, ∑ l, noise v j i l * conj (noise w k i l) =
      if j = k then 2 * ∑ s, v s * conj (w s) else 0 := by
  simp_rw [← dualEntry_direction, noise, trace_contraction, entry_single, dualEntry_single]
  by_cases h : j = k <;> simp [h, Ne.symm, Finset.sum_neg_distrib]

/-- Matrix covariance before removing the vertical part. -/
theorem frame_mul_conj (U : Frame n) (r s j k : Fin n) :
    ∑ i, ∑ l, noise (U r) j i l * conj (noise (U s) k i l) =
      if j = k ∧ r = s then 2 else 0 := by
  have H := congrArg (fun M : Mat n => M r s) (Matrix.mem_unitaryGroup_iff.mp U.property)
  have he : ∑ i, U r i * conj (U s i) = if r = s then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Matrix.one_apply] using H
  rw [noise_mul_conj, he]
  simp [ite_and]


def horizontalDir (i l : Fin n) : Mat n := if i = l then 0 else direction i l

theorem horizontalDir_skew (i l : Fin n) : Skew (horizontalDir i l) := by
  unfold horizontalDir
  split
  · simp [Skew]
  · exact direction_skew _ _

theorem horizontalDir_horizontal (i l : Fin n) : Horizontal (horizontalDir i l) := by
  intro j
  rcases lt_trichotomy i l with h | h | h
  · simp [horizontalDir, h.ne, direction, h, realDir, Matrix.single_apply]
    split_ifs <;> norm_num <;> omega
  · simp [horizontalDir, h]
  · simp [horizontalDir, h.ne.symm, direction, h, h.not_gt, imagDir, Matrix.single_apply]
    split_ifs <;> norm_num <;> omega

theorem offDiagonal_sum {R : Type*} [AddCommGroup R] (f : Fin n → Fin n → R) :
    (∑ i, ∑ l, if i = l then 0 else f i l) = (∑ i, ∑ l, f i l) - ∑ i, f i i := by
  have H (i l : Fin n) : (if i = l then 0 else f i l) =
      f i l - (if i = l then f i l else 0) := by split <;> simp
  simp [H, Finset.sum_sub_distrib]

theorem sum_horizontal_sq (n : ℕ) :
    (∑ i : Fin n, ∑ l, (horizontalDir i l)^2) =
      -(2 * ((n : ℂ) - 1)) • (1 : Mat n) := by
  have H (i l : Fin n) :
      (horizontalDir i l)^2 = if i = l then 0 else (direction i l)^2 := by
    unfold horizontalDir
    split <;> simp
  simp_rw [H, offDiagonal_sum, sum_direction_sq, direction_sq, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, diagonal_sum]
  rw [mul_sub, neg_sub, sub_smul, mul_one, two_smul, neg_smul]
  abel

def horizontalNoise (v : Row n) (j i l : Fin n) := entry v j (horizontalDir i l)

theorem noise_diagonal (v : Row n) (j i : Fin n) :
    noise v j i i = if i = j then v i * (↑(Real.sqrt 2) * I) else 0 := by
  simp [noise, entry, direction, vertical, Matrix.single_apply, ite_and]

theorem horizontal_products (v w : Row n) (j k : Fin n) (g : ℂ → ℂ) (hg : g 0 = 0) :
    ∑ i, ∑ l, horizontalNoise v j i l * g (horizontalNoise w k i l) =
      (∑ i, ∑ l, noise v j i l * g (noise w k i l)) -
        (if j = k then (v j * (↑(Real.sqrt 2) * I)) * g (w j * (↑(Real.sqrt 2) * I)) else 0) := by
  have H (i l : Fin n) : horizontalNoise v j i l * g (horizontalNoise w k i l) =
      if i = l then 0 else noise v j i l * g (noise w k i l) := by
    unfold horizontalNoise horizontalDir noise
    split <;> simp
  simp_rw [H, offDiagonal_sum, noise_diagonal]
  by_cases h : j = k <;> simp [h, hg, apply_ite g, Ne.symm]

theorem horizontal_mul (v w : Row n) (j k : Fin n) :
    ∑ i, ∑ l, horizontalNoise v j i l * horizontalNoise w k i l =
      if j = k then 0 else -2 * (v k * w j) := by
  have H := horizontal_products v w j k id rfl
  simp only [id_eq, noise_mul] at H
  rw [H]
  split
  · subst k
    ring_nf
    rw [I_sq, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
    push_cast
    ring
  · ring

theorem horizontal_mul_conj (v w : Row n) (j k : Fin n) :
    ∑ i, ∑ l, horizontalNoise v j i l * conj (horizontalNoise w k i l) =
      if j = k then 2 * (∑ s, v s * conj (w s)) - 2 * (v j * conj (w j)) else 0 := by
  rw [horizontal_products v w j k _ (map_zero _), noise_mul_conj]
  split
  · simp only [map_mul, conj_ofReal, conj_I]
    ring_nf
    rw [I_sq, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
    push_cast
    ring
  · ring

end FlagAreas.Geometry
