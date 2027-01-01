module

public import FlagAreas.Normal.Feller
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Invariance of full unitary motion under inversion. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

variable {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} {𝒢 : Filtration ℝ≥0 k}
    {V' : ℝ → Γ → Frame n} {s t u : ℝ} {A : Set Ω} {g : FullFlag n → ℂ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem inverse_flow (V : Frame n) (h : Skew H) (t : ℝ) :
    (flow V H t)ᴴ = flow 1 H (-t) * (↑V⁻¹ : Mat n) := by
  simp only [flow,conjTranspose_mul,← Matrix.exp_conjTranspose,conjTranspose_smul,
    star_trivial,show Hᴴ = -H from h,smul_neg,neg_smul]
  change _ = 1 * _ * _
  rw [one_mul]
  rfl

theorem reverse_second (f : ℝ → ℂ) :
    deriv (deriv (fun s => f (-s))) 0 = deriv (deriv f) 0 := by
  rw [show deriv (fun s => f (-s)) = fun s => -deriv f (-s) from funext (deriv_comp_neg f),
    deriv.fun_neg,deriv_comp_neg,neg_zero,neg_neg]

theorem inverse_operator (hf : ContDiff ℝ 2 F) (V : Frame n) :
    matrixOperator direction (fun M => F Mᴴ) V = matrixOperator direction F V⁻¹ := by
  have E := Symmetry.full_translate hf 1 V⁻¹
  rw [one_mul] at E
  rw [← E,matrixOperator,matrixOperator]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp_rw [inverse_flow V (direction_skew i j)]
  exact reverse_second (fun s => F (flow 1 (direction i j) s * (↑V⁻¹ : Mat n)))

def inversePath (U : ℝ → Ω → Frame n) (t : ℝ) (x : Ω) := (U t x)⁻¹

omit [IsProbabilityMeasure P] in
theorem inverse_cont (p : ContinuousFrame P ℱ U) : ContinuousFrame P ℱ (inversePath U) := by
  constructor
  · intro t i j
    exact Complex.continuous_conj.measurable.comp (p.entry t j i)
  · intro t ht i j
    exact Complex.continuous_conj.measurable.comp (p.negative t ht j i)
  exact p.paths.mono fun _ hx => continuous_inv.comp_continuousOn hx

omit [IsProbabilityMeasure P] in
theorem inverse_problem (hp : MatrixProblem direction P ℱ U) :
    MatrixProblem direction P ℱ (inversePath U) := by
  intro F hf
  have hs : ContDiff ℝ 2 (fun M : Mat n => F Mᴴ) := hf.comp (starL ℝ : Mat n ≃L[ℝ] Mat n).contDiff
  apply (hp _ hs).congr
  exact .of_forall fun x t _ => ⟨rfl,inverse_operator hf (U t x)⟩

theorem inverse_law [NeZero n] (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem direction P ℱ U) (hi : ∀ᵐ x ∂P, U 0 x = 1) (ht : 0 ≤ t) :
    P.map (inversePath U t) = P.map (U t) := by
  have E := Uniqueness.deterministic_law direction_skew (inverse_cont p)
    (inverse_problem hp) p hp (hi.mono fun _ hx => by simp [inversePath,hx]) hi
  have H := congrArg (Measure.map (fun w : Uniqueness.Trace n => w ⟨t,ht⟩)) E
  have hm : Measurable (fun w : Uniqueness.Trace n => w ⟨t,ht⟩) := measurable_pi_apply _
  rw [Measure.map_map hm (Uniqueness.trace_meas (inverse_cont p)),
    Measure.map_map hm (Uniqueness.trace_meas p)] at H
  apply (entry_embedding n).map_injective
  rw [Measure.map_map (entry_embedding n).measurable (observed (inverse_cont p) ht),
    Measure.map_map (entry_embedding n).measurable (observed p ht)]
  exact H

end FlagAreas.Normal
