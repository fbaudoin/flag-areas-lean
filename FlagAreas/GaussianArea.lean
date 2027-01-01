module

public import FlagAreas.Gaussian.JointLaw
public import FlagAreas.Joint.Tests
public import FlagAreas.Driver.Matrix
public import FlagAreas.ConditionalArea

/-! The area process, joint generator, two conditional laws and joint limit. -/

open Filter Topology MeasureTheory Set
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas

open Geometry Area Construction SkewProduct

variable {n : ℕ} {r : Fin n}

/-- Sections 4.1–4.4 for one flag diffusion started from any interior flag.
The conditional measure at each time is a centered Gaussian, possibly
degenerate. Its covariance is given by Gaussian.horizontal_covariance. -/
theorem gaussian_flag_sde (hn : 2 ≤ n) (W : FullFlag n) (hw : ∀ j, 0 < W.weights r j) :
    ∃ (P : SkewProduct.Law n) (ℱ : Hist n) (X : FlagPath n) (A : Angles n)
      (U : ℝ → Sample n → Frame n) (B : Driver.Noise n (Sample n)),
      Driver.Solution P ℱ U B (Driver.off n) (n-1 : ℝ) ∧
      MatrixProblem horizontalDir P ℱ U ∧ X = projection U ∧ A = wind (rowPath U r) ∧
      (∀ᵐ ω ∂(P : Measure _), ∀ t, 0 ≤ t → InChart (U t ω) r ∧
        liftMatrix ((X t ω).chart r) (A t ω) = U t ω) ∧
      WithArea P ℱ r W X A ∧ Joint.Problem P ℱ r X A ∧
      Gaussian.Formula 0 P (flagWeights X r) A ∧
      Gaussian.Conditional 0 P (flagWeights X r) A ∧
      Gaussian.ConditionalIncrements 0 P (flagWeights X r) A ∧
      ConditionalArea P (W.weights r) (flagWeights X r) A ∧
      Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) := by
  obtain ⟨P,ℱ,_,_,U,h,q,p,hp,rfl,rfl,e⟩ := Joint.flag_area hn W hw
  have H : ∀ᵐ ω ∂(P : Measure _), InChart (U 0 ω) r ∧
      liftMatrix (W.chart r) 0 = U 0 ω ∧ projection U 0 ω = W := by
    filter_upwards [h.initial,e] with ω hω he
    exact ⟨(he 0 le_rfl).1,by simpa only [hω,wind_zero] using (he 0 le_rfl).2,hω⟩
  obtain ⟨x,hx⟩ := H.exists
  have i : ∀ᵐ ω ∂(P : Measure _), U 0 ω = U 0 x :=
    H.mono fun _ hy => Subtype.ext (hy.2.1.symm.trans hx.2.1)
  have he : flagWeights (projection U) r = massPath (rowPath U r) := by
    funext s ω
    rw [flagWeights,projection,flag_weights]
    rfl
  have g := Gaussian.matrix_formula hp (fun V => horizontal_data V r) hn hx.1 p i
  obtain ⟨B,hB⟩ := Driver.horizontal p hp
  refine ⟨P,ℱ,_,_,U,B,hB,hp,rfl,rfl,e,h,q,he.symm ▸ g,?_,?_,?_,horizontal_matrix_limit hn hx.1 P p i hp⟩
  · rw [he]
    exact g.conditional (Gaussian.masses_obs p r) (fun T => (h.adapted T).mono
      (ℱ.le T) le_rfl) (fun _ _ => rfl)
  · rw [he]
    exact Gaussian.MeshFormula.conditional (Gaussian.matrix_model hp (fun V => horizontal_data V r) hn hx.1 p i).increments
      (Gaussian.masses_obs p r) (fun T => (h.adapted T).mono (ℱ.le T) le_rfl) (fun _ _ => rfl)
  · rw [← hx.2.2,projection,flag_weights]
    exact horizontal_conditional hn hx.1 P p i hp h.sums.left

/-- The area and flag statements with the horizontal lift suppressed. -/
theorem gaussian_flag_increments (hn : 2 ≤ n) (W : FullFlag n) (hw : ∀ j, 0 < W.weights r j) :
    ∃ (P : SkewProduct.Law n) (ℱ : Hist n) (X : FlagPath n) (A : Angles n),
      WithArea P ℱ r W X A ∧ Joint.Problem P ℱ r X A ∧
      Gaussian.Formula 0 P (flagWeights X r) A ∧
      Gaussian.Conditional 0 P (flagWeights X r) A ∧
      Gaussian.ConditionalIncrements 0 P (flagWeights X r) A ∧
      ConditionalArea P (W.weights r) (flagWeights X r) A ∧
      Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) := by
  obtain ⟨P,ℱ,X,A,_,_,_,_,_,_,_,h⟩ := gaussian_flag_sde hn W hw
  exact ⟨P,ℱ,X,A,h⟩

/-- The single-time formulation of the Gaussian area theorem. -/
theorem gaussian_flag_area (hn : 2 ≤ n) (W : FullFlag n) (hw : ∀ j, 0 < W.weights r j) :
    ∃ (P : SkewProduct.Law n) (ℱ : Hist n) (X : FlagPath n) (A : Angles n),
      WithArea P ℱ r W X A ∧ Joint.Problem P ℱ r X A ∧
      Gaussian.Formula 0 P (flagWeights X r) A ∧
      Gaussian.Conditional 0 P (flagWeights X r) A ∧
      ConditionalArea P (W.weights r) (flagWeights X r) A ∧
      Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) := by
  obtain ⟨P,ℱ,X,A,h,q,g,c,_,e,l⟩ := gaussian_flag_increments hn W hw
  exact ⟨P,ℱ,X,A,h,q,g,c,e,l⟩

end FlagAreas
