module

public import FlagAreas.Polar.Angular
public import FlagAreas.GaussianArea

/-! Matrix, affine, radial and angular equations on one filtered probability space. -/

open Filter Topology MeasureTheory Set
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas

open Geometry Area Construction SkewProduct

variable {n : ℕ} {r : Fin n}

/-- Realize the radial and area equations on complementary triangles of
one Brownian family, together with the conditional laws and area limit. -/
theorem polar_flag_sde (hn : 2 ≤ n) (W : FullFlag n) (hw : ∀ j, 0 < W.weights r j) :
    ∃ (P : SkewProduct.Law n) (ℱ : Hist n) (X : FlagPath n) (A : Angles n)
      (U : ℝ → Sample n → Frame n) (B Y : Driver.Noise n (Sample n)),
      Driver.Solution P ℱ U B (Driver.off n) (n-1 : ℝ) ∧
      Driver.AffineEquation P r U B ∧ Polar.Equations P ℱ r U Y (Driver.off n) ∧
      MatrixProblem horizontalDir P ℱ U ∧ X = projection U ∧ A = wind (rowPath U r) ∧
      (∀ᵐ ω ∂(P : Measure _), ∀ t, 0 ≤ t → InChart (U t ω) r ∧
        liftMatrix ((X t ω).chart r) (A t ω) = U t ω) ∧
      WithArea P ℱ r W X A ∧ Joint.Problem P ℱ r X A ∧
      Gaussian.Formula 0 P (flagWeights X r) A ∧
      Gaussian.Conditional 0 P (flagWeights X r) A ∧
      Gaussian.ConditionalIncrements 0 P (flagWeights X r) A ∧
      ConditionalArea P (W.weights r) (flagWeights X r) A ∧
      Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) := by
  obtain ⟨P,ℱ,X,A,U,B,hB,hp,hX,hA,he,h⟩ := gaussian_flag_sde hn W hw
  have hi : Driver.Inside P U r := he.mono fun _ hx t ht => (hx t ht).1
  obtain ⟨ha,Y,hY⟩ := Polar.equations r hB (Polar.symmetric_off n) hp hi
    (Driver.standard_horizontal n) (fun V => horizontal_data V r)
  exact ⟨P,ℱ,X,A,U,B,Y,hB,ha,hY,hp,hX,hA,he,h⟩

end FlagAreas
