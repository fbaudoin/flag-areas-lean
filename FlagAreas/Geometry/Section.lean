module

public import FlagAreas.Geometry.Chart

/-! Reconstruction of a unitary frame from affine coordinates and phases. -/

open Matrix Complex
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Geometry

variable {n : ℕ} {r : Fin n} {Z : Matrix (Fin n) (Fin n) ℂ}

/-- The relations defining the affine image. The pivot row is auxiliary. -/
structure AffineImage (r : Fin n) (Z : Matrix (Fin n) (Fin n) ℂ) : Prop where
  pivot : ∀ j, Z r j = 1
  pair : ∀ j k, j ≠ k → ∑ i ∈ Finset.univ.erase r, conj (Z i j) * Z i k = -1

theorem chart_image (U : Frame n) (h : InChart U r) : AffineImage r (chart U r) :=
  ⟨pivot U r h, fun _ _ => chart_pair U r h⟩

def colLength (Z : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) : ℝ :=
  Real.sqrt (∑ i, ‖Z i j‖ ^ 2)

theorem AffineImage.length_formula (h : AffineImage r Z) (j : Fin n) :
    colLength Z j = Real.sqrt (1 + ∑ i ∈ Finset.univ.erase r, ‖Z i j‖ ^ 2) := by
  rw [colLength, ← Finset.sum_erase_add _ _ (Finset.mem_univ r), h.pivot, norm_one,
      one_pow, add_comm]

theorem AffineImage.length_pos (h : AffineImage r Z) (j : Fin n) : 0 < colLength Z j := by
  rw [h.length_formula]
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem AffineImage.orthogonal (h : AffineImage r Z) {j k : Fin n} (hne : j ≠ k) :
    ∑ i, conj (Z i j) * Z i k = 0 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r), h.pair j k hne,
    h.pivot, h.pivot, map_one, mul_one, neg_add_cancel]

def normalized (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => Z i j / colLength Z j

theorem AffineImage.unitary (h : AffineImage r Z) :
    normalized Z ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  apply Matrix.ext
  intro j k
  simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, normalized, Matrix.of_apply,
    map_div₀, div_mul_div_comm, ← Finset.sum_div, Matrix.one_apply]
  by_cases e : j = k
  · subst k
    rw [ite_eq_left (rfl : j = j), Complex.conj_ofReal, ← pow_two]
    have hn : (colLength Z j : ℂ) ≠ 0 := ofReal_ne_zero.mpr (h.length_pos j).ne'
    rw [div_eq_iff (pow_ne_zero 2 hn), one_mul, ← ofReal_pow, colLength, Real.sq_sqrt
      (Finset.sum_nonneg fun _ _ => sq_nonneg _), ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
  · rw [ite_eq_right e, h.orthogonal e, zero_div]

/-- The canonical section with positive real pivot coordinates. -/
def AffineImage.frame (h : AffineImage r Z) : Frame n := ⟨normalized Z, h.unitary⟩

theorem AffineImage.frame_pivot (h : AffineImage r Z) (j : Fin n) :
    h.frame r j = 1 / (colLength Z j : ℂ) := by
  change Z r j / (colLength Z j : ℂ) = _
  rw [h.pivot]

theorem AffineImage.frame_inChart (h : AffineImage r Z) : InChart h.frame r := by
  intro j
  rw [h.frame_pivot]
  exact div_ne_zero one_ne_zero (ofReal_ne_zero.mpr (h.length_pos j).ne')

theorem AffineImage.chart_frame (h : AffineImage r Z) : chart h.frame r = Z := by
  apply Matrix.ext
  intro i j
  change (Z i j / (colLength Z j : ℂ)) / h.frame r j = _
  rw [h.frame_pivot, div_div_div_cancel_right₀ (ofReal_ne_zero.mpr (h.length_pos j).ne'), div_one]

theorem mem_chart_image_iff :
    AffineImage r Z ↔ ∃ U : Frame n, InChart U r ∧ chart U r = Z := by
  constructor
  · intro h
    exact ⟨h.frame, h.frame_inChart, h.chart_frame⟩
  · rintro ⟨U, hU, rfl⟩
    exact chart_image U hU

end FlagAreas.Geometry
