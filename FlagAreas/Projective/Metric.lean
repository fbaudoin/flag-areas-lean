module

public import FlagAreas.Bundle.Vertical
public import FlagAreas.Normal.Gradient

/-! The affine Fubini–Study metric and the factor of one half on the flag locus. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Projective

variable {n : ℕ} {r : Fin n} {U : Frame n} {A D : Mat n}

open FlagAreas.Bundle (differential)

/-- Squared Fubini–Study speed in the chart with pivot r. -/
def fs (r : Fin n) (z v : Fin n → ℂ) : ℝ :=
  let w := 1 / (1 + ∑ i ∈ Finset.univ.erase r, ‖z i‖^2)
  w * (∑ i ∈ Finset.univ.erase r, ‖v i‖^2) -
    ‖(w : ℂ) * ∑ i ∈ Finset.univ.erase r, conj (z i) * v i‖^2

def product (r : Fin n) (Z V : Mat n) : ℝ :=
  (∑ j, fs r (fun i => Z i j) (fun i => V i j)) / 2

theorem residual (U : Frame n) (D : Mat n) (j : Fin n) (a : ℂ) :
    (∑ i, ‖D i j - U i j * a‖^2) - ‖(∑ i, conj (U i j) * D i j) - a‖^2 =
    (∑ i, ‖D i j‖^2) - ‖∑ i, conj (U i j) * D i j‖^2 := by
  apply Complex.ofReal_injective
  have E (z : ℂ) : (↑(‖z‖^2) : ℂ) = conj z * z := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  have H := column_pair U j j
  simp only [ite_true] at H
  simp only [Complex.ofReal_sub,Complex.ofReal_sum,E,map_sub,map_sum,map_mul,
    starRingEnd_apply,star_star]
  have K : ∑ i, star (U i j) * U i j = (1:ℂ) := H
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib]
  simp_rw [← mul_assoc,← Finset.sum_mul]
  simp_rw [mul_right_comm (star (U _ j)) (star a),← Finset.sum_mul,K,mul_comm (star (D _ j)) (U _ j)]
  ring

theorem pullback (h : InChart U r) (D : Mat n) (j : Fin n) :
    fs r (fun i => chart U r i j) (fun i => differential U r D i j) =
      (∑ i, ‖D i j‖^2) - ‖∑ i, conj (U i j) * D i j‖^2 := by
  have H : differential U r D r j = 0 := by simp [differential,pivot U r h]
  have R := Finset.sum_erase_add Finset.univ (fun i => ‖differential U r D i j‖^2)
    (Finset.mem_univ r)
  rw [H,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at R
  unfold fs
  dsimp only
  rw [← show weights U r j = 1 / (1 + ∑ i ∈ Finset.univ.erase r, ‖chart U r i j‖^2) from weight_radius U r h j]
  rw [Bundle.inner h,R,← residual U D j (D r j / U r j),Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv := norm_ne_zero_iff.mpr (h j)
  simp only [weights,differential,chart,Matrix.of_apply,norm_div,div_pow]
  rw [div_mul_eq_mul_div,← mul_div_assoc]
  field_simp


theorem column_speed (h : InChart U r) (A : Mat n) (j : Fin n) :
    fs r (fun i => chart U r i j) (fun i => differential U r (↑U * A) i j) =
      ∑ i ∈ Finset.univ.erase j, ‖A i j‖^2 := by
  have E : (U : Mat n)ᴴ * ((U : Mat n) * A) = A := by
    rw [← mul_assoc,show (U : Mat n)ᴴ * (U : Mat n) = 1 from Matrix.mem_unitaryGroup_iff'.mp U.property,one_mul]
  have H : ∑ i, conj (U i j) * ((U : Mat n) * A) i j = A j j :=
    congrArg (fun M => M j j) E
  have K : ∀ M : Mat n, ((Mᴴ * M) j j).re = ∑ i, ‖M i j‖^2 := by
    intro M
    simp [Matrix.mul_apply,← Complex.normSq_eq_conj_mul_self]
    simp [Complex.normSq_eq_norm_sq]
  rw [pullback h,H,← K,conjTranspose_mul,mul_assoc,E,K,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j),add_sub_cancel_right]

theorem metric_split (h : InChart U r) (ha : Skew A) :
    metric A A = product r (chart U r) (differential U r (↑U * A)) +
      (∑ j, ‖A j j‖^2) / 2 := by
  rw [column_isometry U ha,product,← add_div,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have E : (U : Mat n)ᴴ * ((U : Mat n) * A) = A := by
    rw [← mul_assoc,show (U : Mat n)ᴴ * (U : Mat n) = 1 from Matrix.mem_unitaryGroup_iff'.mp U.property,one_mul]
  have H : ∑ i, conj (U i j) * ((U : Mat n) * A) i j = A j j :=
    congrArg (fun M => M j j) E
  rw [pullback h,H,sub_add_cancel]

theorem isometry (h : InChart U r) (ha : Skew A) (hh : Horizontal A) :
    metric A A = product r (chart U r) (differential U r (↑U * A)) := by
  unfold Horizontal at hh
  simpa [hh] using metric_split h ha

end FlagAreas.Projective
