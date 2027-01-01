module

public import FlagAreas.Joint.Contract

/-! The joint generator of the affine chart and the horizontal argument increments. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Joint

variable {n : ℕ}


/-- The affine Laplacian term, the angular half-trace and the mixed term.
The last term uses real differentials on the complex affine space. -/
def generator (r : Fin n) (F : Space n → ℂ) (z : AffineSpace n) (a : Coord n) : ℂ :=
  let H := fderiv ℝ (fderiv ℝ F) (z,a)
  affineGenerator r (fun w => F (w,a)) z +
    (∑ j, ∑ k, ↑(angleCov r z j k) * H (axis j) (axis k)) / 2 +
    ∑ j, H (cross r z j,0) (axis j)

def localRead (U : Frame n) (r : Fin n) (a : Coord n) (M : Mat n) : Space n :=
  (ratios r M,fun j => localPhase (a j) (U r j) (M r j))

variable (U : Frame n) (r : Fin n) {F : Space n → ℂ} {a : Coord n}

theorem generator_eq (hu : InChart U r) (hf : ContDiffAt ℝ 2 F (ratios r U,a)) :
    matrixOperator horizontalDir (F ∘ localRead U r a) U =
      generator r F (ratios r U) a := by
  let H := fderiv ℝ (fderiv ℝ F) (ratios r U,a)
  let L := fderiv ℝ F (ratios r U,a)
  have he (i l : Fin n) : deriv (deriv (fun s =>
      (F ∘ localRead U r a) (flow U (horizontalDir i l) s))) 0 =
      deriv (deriv (fun s => F (ratios r (flow U (horizontalDir i l) s),a))) 0 +
      H (0,angleSpeed U r (horizontalDir i l)) (0,angleSpeed U r (horizontalDir i l)) +
      L (0,accel U r (horizontalDir i l)) +
      2 * H (chartSpeed U r i l,0) (0,angleSpeed U r (horizontalDir i l)) :=
    split_second (affine_jet U r hu i l) (angle_jet U r hu a _) hf
  have ha : ContDiffAt ℝ 2 (fun z => F (z,a)) (ratios r U) :=
    hf.comp (f := fun z : AffineSpace n => (z,a)) (ratios r U) (contDiffAt_id.prodMk contDiffAt_const)
  unfold generator
  rw [← horizontal_affine_generator U r hu ha]
  unfold matrixOperator
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,contract_angle U r hu,
    contract_cross U r hu,contract_drift,add_zero]
  dsimp only [H]
  ring

open Wirtinger

/-- Each real mixed term splits into the two conjugate Wirtinger terms. -/
theorem mixed_wirtinger (H : Hessian n) (z : AffineSpace n) (j : Fin n) :
    let L := (H.flip (axis j)).comp (ContinuousLinearMap.inl ℝ (AffineSpace n) (Coord n))
    H (cross r z j,0) (axis j) =
      ∑ p, (cross r z j p * dz L p + conj (cross r z j p) * db L p) :=
  split_linear ((H.flip (axis j)).comp (ContinuousLinearMap.inl ℝ (AffineSpace n) (Coord n))) (cross r z j)

end FlagAreas.Joint
