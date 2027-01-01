module

public import FlagAreas.FrameProblem
public import FlagAreas.Geometry.Squares

/-! Chart non-exit from a global martingale problem on unitary frames.
Neither lifted angles nor singular tests are needed for this part. -/

open MeasureTheory Set Filter Topology Complex
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Geometry

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {D : Directions n} {B : Cov n}

/-- Half the sum of squares acting on a global test of the matrix. -/
def matrixOperator (D : Directions n) (F : Mat n → ℂ) (V : Frame n) : ℂ :=
  (∑ i, ∑ l, deriv (deriv (fun s => F (flow V (D i l) s))) 0) / 2

def MatrixProblem (D : Directions n) (P : Measure Ω) (ℱ : Filtration ℝ≥0 m)
    (U : ℝ → Ω → Frame n) : Prop :=
  ∀ F : Mat n → ℂ, ContDiff ℝ 2 F →
    LocalTest P ℱ (fun t ω => F (U t ω)) (fun t ω => matrixOperator D F (U t ω))

def matrixBarrier (r j : Fin n) (δ : ℝ) (M : Mat n) : ℂ :=
  ↑(barrier δ (‖M r j‖ ^ 2))

theorem matrixBarrier_smooth (r j : Fin n) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 2 (matrixBarrier r j δ) := by
  have he : ContDiff ℝ 2 (fun M : Mat n => M r j) :=
    (Matrix.entryLinearMap ℝ ℂ r j).toContinuousLinearMap.contDiff
  have h : ContDiff ℝ 2 (fun M : Mat n => δ + ‖M r j‖ ^ 2) :=
    contDiff_const.add (by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hr := Complex.reCLM.contDiff.comp he
      have hi := Complex.imCLM.contDiff.comp he
      exact (hr.mul hr).add (hi.mul hi))
  exact Complex.ofRealCLM.contDiff.comp
    (h.log (fun M => (add_pos_of_pos_of_nonneg hδ (sq_nonneg _)).ne')).neg

theorem matrixBarrier_op (h : ∀ X : Frame n, matrixData D (X r) = rowModel B (X r))
    (V : Frame n) (j : Fin n) {δ : ℝ} (hδ : 0 < δ) :
    matrixOperator D (matrixBarrier r j δ) V =
      ↑(radialGenerator (n - 1 : ℝ) (barrier δ) (weights V r j)) := by
  let g (y : Coord n) := (barrier δ (y j) : ℂ)
  have hc : ContDiffAt ℝ 2 (fun p : Coord n × Coord n => δ + p.1 j)
      (weights V r, (0 : Coord n)) := by fun_prop
  have hf : ContDiffAt ℝ 2 (fun p : Coord n × Coord n => g p.1) (weights V r, 0) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (hc.log (add_pos_of_pos_of_nonneg hδ (weights_mem V r j).1).ne').neg
  change squares D V r 0 (fun y _ => g y) = _
  rw [squares_radial D V r 0 g hf, h]
  exact (polar_radial B (V r) g 0).trans (jointGenerator_radial _ _ _ _)

theorem MatrixProblem.barrier_test (p : MatrixProblem D P ℱ U)
    (h : ∀ X : Frame n, matrixData D (X r) = rowModel B (X r))
    (j : Fin n) (δ : ℝ) (hδ : 0 < δ) :
    LocalTest P ℱ (fun t ω => barrier δ (weights (U t ω) r j))
      (fun t ω => radialGenerator (n - 1 : ℝ) (barrier δ) (weights (U t ω) r j)) := by
  have H := p (matrixBarrier r j δ) (matrixBarrier_smooth r j hδ)
  simp_rw [matrixBarrier_op h _ j hδ] at H
  exact LocalTest.of_complex H

theorem frame_nonexit [IsProbabilityMeasure P]
    (tests : ∀ (j : Fin n) (δ : ℝ), 0 < δ →
      LocalTest P ℱ (fun t ω => barrier δ (weights (U t ω) r j))
        (fun t ω => radialGenerator (n - 1 : ℝ) (barrier δ) (weights (U t ω) r j)))
    (hn : 2 ≤ n) (hv : InChart V r)
    (paths : ∀ᵐ ω ∂P, ContinuousOn (fun t => U t ω) (Ici 0))
    (init : ∀ᵐ ω ∂P, U 0 ω = V) : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → InChart (U t ω) r := by
  have hd : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have pos (j : Fin n) : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → 0 < weights (U t ω) r j := by
    refine radial_nonexit (Y := fun t ω => weights (U t ω) r j) hd (weight_pos V r hv j)
      (init.mono fun ω hω => by rw [hω]) ?_ (tests j)
    filter_upwards [paths] with ω hω
    have hc : Continuous (fun X : Frame n => (X : Mat n)) := continuous_subtypeVal
    exact ⟨(((hc.matrix_elem r j).comp_continuousOn hω).norm).pow 2,
      fun t _ => weights_mem _ _ _⟩
  filter_upwards [ae_all_iff.mpr pos] with ω hp
  intro t ht j hj
  have hj' := hp j t ht
  simp [weights, hj] at hj'

theorem MatrixProblem.nonexit [IsProbabilityMeasure P] (p : MatrixProblem D P ℱ U)
    (h : ∀ X : Frame n, matrixData D (X r) = rowModel B (X r))
    (hn : 2 ≤ n) (hv : InChart V r)
    (paths : ∀ᵐ ω ∂P, ContinuousOn (fun t => U t ω) (Ici 0))
    (init : ∀ᵐ ω ∂P, U 0 ω = V) : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → InChart (U t ω) r :=
  frame_nonexit (p.barrier_test h) hn hv paths init

end FlagAreas.Geometry
