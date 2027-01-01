module

public import FlagAreas.Joint.Jets

/-! Contracting the real Hessian against angular and mixed covariances. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Joint

variable {n : ℕ}


def axis (j : Fin n) : Space n := (0,Pi.single j 1)

theorem expand (L : Space n →L[ℝ] ℂ) (b : Coord n) :
    L (0,b) = ∑ j, (b j : ℂ) * L (axis j) := by
  have E : ((0,b) : Space n) = ∑ j, b j • axis j := by
    let J := ContinuousLinearMap.inr ℝ (AffineSpace n) (Coord n)
    have he : b = ∑ j, b j • Pi.single j (1 : ℝ) := by
      funext i; simp [Finset.sum_apply,Pi.single_apply]
    have h := congrArg J he
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h
  rw [E,map_sum]
  simp only [map_smul,Complex.real_smul]

theorem angle_split (H : Hessian n) (b : Coord n) :
    H (0,b) (0,b) = ∑ j, ∑ k, ↑(b j * b k) * H (axis j) (axis k) := by
  change H.flip (0,b) (0,b) = _
  rw [expand]
  change (∑ j, ↑(b j) * H (axis j) (0,b)) = _
  simp_rw [expand,Finset.mul_sum,← mul_assoc,Complex.ofReal_mul]

variable (U : Frame n) (r : Fin n)

theorem contract_angle (hu : InChart U r) (H : Hessian n) :
    ∑ i, ∑ l, H (0,angleSpeed U r (horizontalDir i l)) (0,angleSpeed U r (horizontalDir i l)) =
      ∑ j, ∑ k, ↑(angleCov r (ratios r U) j k) * H (axis j) (axis k) := by
  simp_rw [angle_split,← angle_cov U r hu,Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_comm.trans
  conv_lhs =>
    arg 2; ext l
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs =>
    arg 2; ext l
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem contract_cross (hu : InChart U r) (H : Hessian n) :
    ∑ i, ∑ l, H (chartSpeed U r i l,0) (0,angleSpeed U r (horizontalDir i l)) =
      ∑ j, H (cross r (ratios r U) j,0) (axis j) := by
  simp_rw [expand]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let L : AffineSpace n →L[ℝ] ℂ := (H.flip (axis j)).comp (ContinuousLinearMap.inl ℝ _ _)
  change _ = L (cross r (ratios r U) j)
  rw [← cross_sum U r hu]
  simp only [map_sum,map_smul,Complex.real_smul]
  rfl

theorem contract_drift (L : Space n →L[ℝ] ℂ) :
    ∑ i, ∑ l, L (0,accel U r (horizontalDir i l)) = 0 := by
  let K : Coord n →L[ℝ] ℂ := L.comp (ContinuousLinearMap.inr ℝ _ _)
  change ∑ i, ∑ l, K (accel U r (horizontalDir i l)) = 0
  simp_rw [← map_sum,angle_drift,map_zero]

end FlagAreas.Joint
