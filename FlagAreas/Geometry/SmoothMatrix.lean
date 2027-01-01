module

public import FlagAreas.LiftProcess
public import FlagAreas.Patching.Glue
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Continuity and boundedness of matrix tests on a compact unitary group. -/

open Filter Topology MeasureTheory Set Matrix Complex
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Geometry

variable {n : ℕ} {F : Mat n → ℂ}

def along (H : Mat n) (F : Mat n → ℂ) (M : Mat n) : ℂ :=
  fderiv ℝ F M (M * H)

theorem along_contDiff (h : ContDiff ℝ 2 F) (H : Mat n) : ContDiff ℝ 1 (along H F) :=
  (h.fderiv_right (by norm_num)).clm_apply (contDiff_id.mul contDiff_const)

theorem deriv_flow_test (U : Frame n) (H : Mat n) (t : ℝ)
    (h : Differentiable ℝ F) :
    deriv (fun s => F (flow U H s)) t = along H F (flow U H t) :=
  ((h _).hasFDerivAt.comp_hasDerivAt t (flow_deriv U H t)).deriv

theorem matrixOperator_eq (D : Directions n) (h : ContDiff ℝ 2 F) (U : Frame n) :
    matrixOperator D F U = (∑ i, ∑ j, along (D i j) (along (D i j) F) U) / 2 := by
  unfold matrixOperator
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hd := h.differentiable (by norm_num)
  rw [show deriv (fun s => F (flow U (D i j) s)) =
      (fun t => along (D i j) F (flow U (D i j) t)) from
    funext fun t => deriv_flow_test U (D i j) t hd,
    deriv_flow_test U (D i j) 0 ((along_contDiff h _).differentiable (by norm_num)), flow_zero]

def extendedOperator (D : Directions n) (F : Mat n → ℂ) (M : Mat n) :=
  (∑ i, ∑ j, along (D i j) (along (D i j) F) M) / 2

theorem extendedOperator_continuous (D : Directions n) (h : ContDiff ℝ 2 F) :
    Continuous (extendedOperator D F) := by
  refine Continuous.div_const (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ?_) _
  have hc := (along_contDiff h (D i j)).continuous_fderiv (by norm_num)
  exact hc.clm_apply (continuous_id.mul continuous_const)

theorem matrixOperator_continuous (D : Directions n) (h : ContDiff ℝ 2 F) :
    Continuous (matrixOperator D F) := by
  rw [show matrixOperator D F = fun U : Frame n => extendedOperator D F U from
    funext (matrixOperator_eq D h)]
  exact (extendedOperator_continuous D h).comp continuous_subtypeVal

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n}

theorem ContinuousFrame.eval (p : ContinuousFrame P ℱ U) (t : ℝ) (ht : 0 ≤ t)
    (h : Continuous F) : Measurable fun ω => F (U t ω) := by
  have hc : Continuous (fun x : Fin n → Fin n → ℂ => F (Matrix.of x)) :=
    h.comp (continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i))
  refine hc.measurable.comp (f := fun ω i j => U t ω i j) ?_
  exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (p.entry ⟨t, ht⟩ i j).mono (ℱ.le _) le_rfl

theorem ContinuousFrame.bounded (p : ContinuousFrame P ℱ U)
    (D : Directions n) (h : ContDiff ℝ 2 F) :
    BoundedTest P (fun t ω => F (U t ω)) (fun t ω => matrixOperator D F (U t ω)) := by
  have hc := matrixOperator_continuous D h
  refine ⟨fun t ht => (p.eval t ht h.continuous).aestronglyMeasurable, ?_,
    p.paths.mono fun ω hω => hc.comp_continuousOn hω, ?_⟩
  · intro t ht
    simp_rw [matrixOperator_eq D h]
    exact (p.eval t ht (extendedOperator_continuous D h)).aestronglyMeasurable
  · have hf : Continuous (fun V : Frame n => F V) := h.continuous.comp continuous_subtypeVal
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨max 0 (max C K), le_max_left _ _, ae_of_all _ fun ω t _ =>
      ⟨(hC _ trivial).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (hK _ trivial).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

end FlagAreas.Geometry
