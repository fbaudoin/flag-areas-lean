module

public import FlagAreas.Geometry.Chart
import Mathlib.Tactic.Linarith

/-! Trace normalization and the quadratic correction in §3.1. -/

open Matrix Complex
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Geometry

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

def Skew (A : Mat n) : Prop := Aᴴ = -A

/-- Real trace pairing on skew-Hermitian matrices. -/
def metric (A B : Mat n) : ℝ := -(A * B).trace.re / 2

def realDir (i j : Fin n) : Mat n := single i j 1 - single j i 1

def imagDir (i j : Fin n) : Mat n := single i j I + single j i I

def vertical (i : Fin n) : Mat n := single i i (↑(Real.sqrt 2) * I)

/-- Use the upper triangle for real directions, the lower triangle
for imaginary directions and the diagonal for the torus. -/
def direction (i j : Fin n) : Mat n :=
  if i < j then realDir i j else if j < i then imagDir i j else vertical i

theorem direction_skew (i j : Fin n) : Skew (direction i j) := by
  unfold direction Skew
  split_ifs
  · simp [realDir, conjTranspose_sub]
  · simp [imagDir, Matrix.single_neg, add_comm]
  · simp [vertical, Matrix.single_neg]

theorem realDir_sq (i j : Fin n) (h : i ≠ j) :
    (realDir i j)^2 = -single i i 1 - single j j 1 := by
  rw [realDir, sq, sub_mul, mul_sub, mul_sub,
    single_mul_single_of_ne _ _ _ _ h.symm, single_mul_single_of_ne _ _ _ _ h,
    single_mul_single_same, single_mul_single_same]
  simp

theorem imagDir_sq (i j : Fin n) (h : i ≠ j) :
    (imagDir i j)^2 = -single i i 1 - single j j 1 := by
  rw [imagDir, sq, add_mul, mul_add, mul_add,
    single_mul_single_of_ne _ _ _ _ h.symm, single_mul_single_of_ne _ _ _ _ h,
    single_mul_single_same, single_mul_single_same]
  simp [sub_eq_add_neg, Matrix.single_neg]

theorem vertical_sq (i : Fin n) :
    (vertical i)^2 = -single i i 1 - single i i 1 := by
  have H : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [vertical, sq, single_mul_single_same, ← sq, mul_pow, H, I_sq, sub_eq_add_neg,
      Matrix.single_neg, ← single_add]
  congr 1
  ring

theorem direction_sq (i j : Fin n) :
    (direction i j)^2 = -single i i 1 - single j j 1 := by
  rcases lt_trichotomy i j with h | h | h
  · rw [direction, ite_eq_left h, realDir_sq i j h.ne]
  · subst j
    simpa [direction] using vertical_sq i
  · rw [direction, ite_eq_right h.not_gt, ite_eq_left h, imagDir_sq i j h.ne.symm]

theorem diagonal_sum (n : ℕ) :
    ∑ i : Fin n, (single i i 1 : Mat n) = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · simp [Matrix.single_apply, Matrix.one_apply]
  · intro k _ h
    simp [h]
  · simp

/-- The factor 2 cancels the 1/2 in the Stratonovich to Itô correction. -/
theorem sum_direction_sq (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, (direction i j)^2) =
      -(2 * (n : ℂ)) • (1 : Mat n) := by
  simp_rw [direction_sq, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum, diagonal_sum]
  rw [neg_smul, two_mul, add_smul, Nat.cast_smul_eq_nsmul]
  abel

theorem metric_sum_sq (A : Mat n) (ha : Skew A) :
    metric A A = (∑ i, ∑ j, ‖A i j‖ ^ 2) / 2 := by
  have he : (A * Aᴴ).trace.re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.mul_conj]
    simp [normSq_eq_norm_sq]
  rw [ha, mul_neg, Matrix.trace_neg, neg_re] at he
  rw [metric, he]

theorem Skew.entry {A : Mat n} (ha : Skew A) (i j : Fin n) : A j i = -conj (A i j) := by
  have H := congrArg (fun M : Mat n => M j i) ha
  simpa [Complex.star_def, neg_eq_iff_eq_neg] using H.symm

private theorem trace_entry (A : Mat n) (i j : Fin n) (z : ℂ) :
    (A * single i j z).trace = A j i * z := by
  rw [trace_mul_single]
  rfl

theorem metric_real {A : Mat n} (ha : Skew A) (i j : Fin n) :
    metric A (realDir i j) = (A i j).re := by
  rw [metric, realDir, mul_sub, trace_sub, trace_entry, trace_entry, ha.entry i j]
  simp

theorem metric_imag {A : Mat n} (ha : Skew A) (i j : Fin n) :
    metric A (imagDir i j) = (A i j).im := by
  rw [metric, imagDir, mul_add, trace_add, trace_entry, trace_entry, ha.entry i j]
  simp

theorem metric_vertical (A : Mat n) (i : Fin n) :
    metric A (vertical i) = (A i i).im * Real.sqrt 2 / 2 := by
  rw [metric, vertical, trace_entry]
  simp

theorem metric_direction (i j k l : Fin n) :
    metric (direction i j) (direction k l) = if i = k ∧ j = l then 1 else 0 := by
  have h := direction_skew i j
  rcases lt_trichotomy k l with hkl | hkl | hkl
  case' inl => rw [show direction k l = realDir k l by simp [direction, hkl], metric_real h]
  case' inr.inl =>
    subst l
    rw [show direction k k = vertical k by simp [direction], metric_vertical]
  case' inr.inr => rw [show direction k l = imagDir k l by simp [direction, hkl, hkl.not_gt], metric_imag h]
  all_goals
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [direction, hij, realDir, Matrix.single_apply]
      split_ifs <;> norm_num <;> omega
    · subst j
      simp [direction, vertical, Matrix.single_apply]
      split_ifs <;> first | omega | norm_num [← sq, Real.sq_sqrt]
    · simp [direction, hij, hij.not_gt, imagDir, Matrix.single_apply]
      split_ifs <;> norm_num <;> omega

theorem metric_ext {A B : Mat n} (ha : Skew A) (hb : Skew B)
    (h : ∀ i j, metric A (direction i j) = metric B (direction i j)) : A = B := by
  have huv (i j : Fin n) (hlt : i < j) : A i j = B i j := by
    have hr := h i j
    have hi := h j i
    rw [show direction i j = realDir i j by simp [direction, hlt], metric_real ha,
      metric_real hb] at hr
    rw [show direction j i = imagDir j i by simp [direction, hlt, hlt.not_gt],
      metric_imag ha, metric_imag hb, ha.entry i j, hb.entry i j] at hi
    exact Complex.ext hr (by simpa using hi)
  ext i j : 1
  rcases lt_trichotomy i j with hij | hij | hij
  · exact huv i j hij
  · subst j
    have hv := h i i
    simp [direction, metric_vertical] at hv
    apply Complex.ext
    · have h1 := congrArg Complex.re (ha.entry i i)
      have h2 := congrArg Complex.re (hb.entry i i)
      simp at h1 h2
      linarith
    · exact hv
  · rw [ha.entry j i, hb.entry j i, huv j i hij]

def combine (a : Fin n → Fin n → ℝ) : Mat n :=
  ∑ i, ∑ j, a i j • direction i j

theorem combine_skew (a : Fin n → Fin n → ℝ) : Skew (combine a) := by
  unfold Skew combine
  simp [conjTranspose_sum, show ∀ i j : Fin n, (direction i j)ᴴ = -direction i j from
    direction_skew, Finset.sum_neg_distrib]

theorem metric_combine (a : Fin n → Fin n → ℝ) (B : Mat n) :
    metric (combine a) B = ∑ i, ∑ j, a i j * metric (direction i j) B := by
  simp only [combine, metric, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul,
    Complex.re_sum, Complex.smul_re, smul_eq_mul, ← Finset.sum_neg_distrib,
    Finset.sum_div, mul_div_assoc', mul_neg]

theorem metric_combine_direction (a : Fin n → Fin n → ℝ) (i j : Fin n) :
    metric (combine a) (direction i j) = a i j := by
  simp [metric_combine, metric_direction, ite_and]

theorem expansion {A : Mat n} (ha : Skew A) :
    combine (fun i j => metric A (direction i j)) = A := by
  apply metric_ext (combine_skew _) ha
  exact metric_combine_direction _

theorem unitary_correction (U : Frame n) :
    (1 / 2 : ℂ) • (∑ i, ∑ j, ((U : Mat n) * direction i j) * direction i j) =
      -(n : ℂ) • (U : Mat n) := by
  simp_rw [mul_assoc, ← sq, ← Matrix.mul_sum, sum_direction_sq, Matrix.mul_smul, mul_one,
    smul_smul]
  congr 1
  ring

theorem metric_conjugate (U : Frame n) (A B : Mat n) :
    metric ((U : Mat n) * A * (U : Mat n)ᴴ) ((U : Mat n) * B * (U : Mat n)ᴴ) =
      metric A B := by
  have he : (U : Mat n)ᴴ * (U : Mat n) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  rw [metric, ← mul_assoc, ← mul_assoc, mul_assoc _ (U : Mat n)ᴴ, he, mul_one,
    Matrix.trace_mul_cycle, ← mul_assoc, he, one_mul, metric]

theorem column_isometry (U : Frame n) {A : Mat n} (ha : Skew A) :
    metric A A = (∑ j, ∑ i, ‖((U : Mat n) * A) i j‖ ^ 2) / 2 := by
  have he : (U : Mat n)ᴴ * (U : Mat n) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have H (M : Mat n) : (Mᴴ * M).trace.re = ∑ j, ∑ i, ‖M i j‖ ^ 2 := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← Complex.normSq_eq_conj_mul_self]
    simp [normSq_eq_norm_sq]
  rw [← H, conjTranspose_mul, ← mul_assoc, mul_assoc Aᴴ, he, mul_one, ha,
    neg_mul, trace_neg, neg_re, metric]

def Horizontal (A : Mat n) : Prop := ∀ j, A j j = 0

theorem horizontal_iff {A : Mat n} (ha : Skew A) :
    Horizontal A ↔ ∀ i, metric A (vertical i) = 0 := by
  constructor
  · intro h i
    simp [metric_vertical, h i]
  · intro h i
    have hr := congrArg Complex.re (ha.entry i i)
    simp at hr
    apply Complex.ext
    · simp
      linarith
    · simpa [metric_vertical] using h i

theorem hopf_iff (U : Frame n) (A : Mat n) :
    (∀ j, ∑ i, conj (U i j) * ((U : Mat n) * A) i j = 0) ↔ Horizontal A := by
  have he : (U : Mat n)ᴴ * (U : Mat n) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have H (j : Fin n) : ∑ i, conj (U i j) * ((U : Mat n) * A) i j = A j j := by
    change ((U : Mat n)ᴴ * ((U : Mat n) * A)) j j = _
    rw [← mul_assoc, he, one_mul]
  simp only [H, Horizontal]

end FlagAreas.Geometry
