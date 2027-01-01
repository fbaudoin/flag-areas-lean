module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Affine coordinates on the unitary frame model of full flags (§2.1).
Any row can be used as pivot, including the last row in the paper. -/

open Matrix Complex
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Geometry

abbrev Frame (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ

variable {n : ℕ} (U : Frame n) (r : Fin n)

/-- Squared moduli in row r give barycentric coordinates. -/
def weights (j : Fin n) : ℝ := ‖U r j‖ ^ 2

theorem weights_sum : ∑ j, weights U r j = 1 := by
  apply ofReal_injective
  have H := congrFun (congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M r)
    (Matrix.mem_unitaryGroup_iff.mp U.property)) r
  simpa [weights, Complex.normSq_eq_norm_sq, Matrix.mul_apply, Matrix.star_apply, Complex.star_def,
    Complex.mul_conj, ofReal_sum] using H

theorem weights_mem (j : Fin n) : weights U r j ∈ Set.Icc (0 : ℝ) 1 := by
  have h (k : Fin n) : 0 ≤ weights U r k := sq_nonneg _
  exact ⟨h j, (Finset.single_le_sum (f := weights U r) (fun i _ => h i)
    (Finset.mem_univ j)).trans_eq (weights_sum U r)⟩

theorem column_pair (j k : Fin n) :
    ∑ i, conj (U i j) * U i k = if j = k then 1 else 0 := by
  have H := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M j k)
    (Matrix.mem_unitaryGroup_iff'.mp U.property)
  simpa [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Matrix.one_apply] using H

theorem column_norm (j : Fin n) : ∑ i, ‖U i j‖ ^ 2 = 1 := by
  apply ofReal_injective
  simpa [Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_conj_mul_self, ofReal_sum] using column_pair U j j

def InChart : Prop := ∀ j, U r j ≠ 0

/-- Keep the pivot row of ones to avoid reindexing all other rows. -/
def chart : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => U i j / U r j

def radiusSq (j : Fin n) : ℝ := ∑ i ∈ Finset.univ.erase r, ‖chart U r i j‖ ^ 2

theorem pivot (h : InChart U r) (j : Fin n) : chart U r r j = 1 :=
  div_self (h j)

theorem weight_pos (h : InChart U r) (j : Fin n) : 0 < weights U r j :=
  sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (h j))

theorem weight_radius (h : InChart U r) (j : Fin n) :
    weights U r j = 1 / (1 + radiusSq U r j) := by
  have sum : (∑ i, ‖chart U r i j‖ ^ 2) = 1 / weights U r j := by
    simp only [chart, Matrix.of_apply, norm_div, div_pow, ← Finset.sum_div, column_norm, weights]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r), pivot U r h, norm_one, one_pow,
    add_comm] at sum
  unfold radiusSq
  rw [sum, one_div, one_div, inv_inv]

theorem chart_pair (h : InChart U r) {j k : Fin n} (hne : j ≠ k) :
    ∑ i ∈ Finset.univ.erase r, conj (chart U r i j) * chart U r i k = -1 := by
  have sum : (∑ i, conj (chart U r i j) * chart U r i k) = 0 := by
    simp only [chart, Matrix.of_apply, map_div₀, div_mul_div_comm, ← Finset.sum_div,
      column_pair, ite_eq_right hne, zero_div]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r), pivot U r h, pivot U r h,
    map_one, mul_one] at sum
  exact eq_neg_of_add_eq_zero_left sum

/-- Right multiplication by a diagonal unitary in column notation. -/
def SamePhases (V : Frame n) : Prop :=
  ∃ d : Fin n → ℂ, (∀ j, ‖d j‖ = 1) ∧ ∀ i j, V i j = U i j * d j

variable {U r} {V : Frame n}

theorem SamePhases.weights_eq (h : SamePhases U V) (r : Fin n) :
    weights V r = weights U r := by
  obtain ⟨d, hn, hd⟩ := h
  funext j
  simp [weights, hd, hn]

theorem SamePhases.chart_eq (h : SamePhases U V) (r : Fin n) :
    chart U r = chart V r := by
  obtain ⟨d, hn, hd⟩ := h
  ext i j
  have hne : d j ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  simp [chart, hd, mul_div_mul_right _ _ hne]

theorem chart_eq_iff (hU : InChart U r) (hV : InChart V r) :
    chart U r = chart V r ↔ SamePhases U V := by
  refine ⟨fun h => ?_, fun h => h.chart_eq r⟩
  have hw (j : Fin n) : weights U r j = weights V r j := by
    rw [weight_radius U r hU, weight_radius V r hV]
    simp only [radiusSq, h]
  refine ⟨fun j => V r j / U r j, fun j => ?_, fun i j => ?_⟩
  · have hn := congrArg Real.sqrt (hw j)
    simp only [weights, Real.sqrt_sq (norm_nonneg _)] at hn
    rw [norm_div, ← hn, div_self (norm_ne_zero_iff.mpr (hU j))]
  · have he : U i j / U r j = V i j / V r j :=
      congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) h
    rw [← mul_div_assoc, eq_div_iff (hU j)]
    exact ((div_eq_div_iff (hU j) (hV j)).mp he).symm

end FlagAreas.Geometry
