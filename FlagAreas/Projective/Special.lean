module

public import FlagAreas.Projective.Determinant
public import FlagAreas.Uniqueness.Event

/-! Conservation of determinant for horizontal frame diffusions. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Projective

variable {n : ℕ} {r : Fin n} {U : Frame n} {A B D V W : Mat n}
open FlagAreas.Bundle (differential base)


open MeasureTheory
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Frame n} {t : ℝ}

theorem det_smooth (n : ℕ) : ContDiff ℝ 2 (fun M : Mat n => M.det) := by
  simp_rw [Matrix.det_apply']
  have he (i j : Fin n) : ContDiff ℝ 2 (fun M : Mat n => M i j) :=
    (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => he (σ i) i)

theorem det_flow (U : Frame n) (ha : Skew A) (hh : Horizontal A) (t : ℝ) :
    HasDerivAt (fun s => (flow U A s).det) 0 t := by
  let V : Frame n := ⟨flow U A t,flow_unitary U ha t⟩
  have H := det_deriv (U := V) (F := flow U A) (t := t) rfl (flow_deriv U A t)
  have he : (V : Mat n)ᴴ * flow U A t = 1 := Matrix.mem_unitaryGroup_iff'.mp V.property
  have hz : A.trace = 0 := by simp [Matrix.trace,Matrix.diag_apply,show ∀ j, A j j = 0 from hh]
  rwa [← mul_assoc,he,one_mul,hz,mul_zero] at H

theorem det_op (U : Frame n) :
    matrixOperator horizontalDir (fun M => M.det) U = 0 := by
  have H (i j : Fin n) : deriv (fun s => (flow U (horizontalDir i j) s).det) = fun _ => 0 :=
    funext fun s => (det_flow U (horizontalDir_skew i j) (horizontalDir_horizontal i j) s).deriv
  simp [matrixOperator,H]

def detPath (X : ℝ → Ω → Frame n) (t : ℝ) (ω : Ω) := (X t ω : Mat n).det

theorem det_unit (U : Frame n) : conj (U : Mat n).det * (U : Mat n).det = 1 :=
  (Matrix.det_of_mem_unitary U.property).1

theorem det_norm (U : Frame n) : ‖(U : Mat n).det‖ = 1 := by
  have h := det_unit U
  rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq] at h
  have H := congrArg Complex.re h
  simp only [Complex.ofReal_re,Complex.one_re] at H
  nlinarith [norm_nonneg (U : Mat n).det]

omit [IsProbabilityMeasure P] in
theorem det_seen (p : ContinuousFrame P ℱ X) (s : ℝ≥0) :
    Measurable[ℱ s] (detPath X s) := by
  have H := p.entry s
  let _ := ℱ s
  unfold detPath
  simp_rw [Matrix.det_apply']
  fun_prop

theorem det_int (p : ContinuousFrame P ℱ X) (ht : 0 ≤ t) : Integrable (detPath X t) P :=
  (integrable_const (1:ℝ)).mono' (p.eval t ht (det_smooth n).continuous).aestronglyMeasurable
    (.of_forall fun _ => (det_norm _).le)

theorem det_cond (p : ContinuousFrame P ℱ X) (h : MatrixProblem horizontalDir P ℱ X)
    (ht : 0 ≤ t) : detPath X 0 =ᵐ[P] P[detPath X t | ℱ 0] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le _) (det_int p ht)
    (fun _ _ _ => (det_int p le_rfl).integrableOn) ?_ (det_seen p 0).aestronglyMeasurable
  intro E he _
  have H := Uniqueness.event_mean (h _ (det_smooth n)) (p.bounded _ (det_smooth n))
    (le_refl 0) (A := E) (by rw [Real.toNNReal_zero];exact he) ht
  simpa [compensated,accumulated,det_op,detPath] using H.symm

theorem det_fixed (p : ContinuousFrame P ℱ X) (h : MatrixProblem horizontalDir P ℱ X)
    (ht : 0 ≤ t) : detPath X t =ᵐ[P] detPath X 0 := by
  let f (ω : Ω) := conj (detPath X 0 ω) * detPath X t ω
  have hm : Measurable[ℱ 0] (fun ω => conj (detPath X 0 ω)) :=
    Complex.continuous_conj.measurable.comp (det_seen p 0)
  have he (ω : Ω) : ‖f ω‖ = 1 := by simp [f,detPath,det_norm]
  have hi : Integrable f P := (integrable_const (1:ℝ)).mono'
    (((hm.mono (ℱ.le _) le_rfl).aestronglyMeasurable).mul (det_int p ht).aestronglyMeasurable)
    (.of_forall fun ω => (he ω).le)
  have H := condExp_bilin_of_stronglyMeasurable_left
    (ContinuousLinearMap.mul ℝ ℂ) hm.stronglyMeasurable (g := detPath X t) hi (det_int p ht)
  have G : P[f | ℱ 0] =ᵐ[P] fun _ => (1:ℂ) := by
    filter_upwards [H,det_cond p h ht] with ω hw hv
    exact hw.trans (show conj (detPath X 0 ω) * P[detPath X t | ℱ 0] ω = 1 from
      by rw [← hv];exact det_unit _)
  have I : ∫ ω, f ω ∂P = 1 := by
    rw [← integral_condExp (ℱ.le 0),integral_congr_ae G,integral_const,probReal_univ,one_smul]
  have hn (ω : Ω) : 0 ≤ 1 - (f ω).re := sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (he ω))
  have J : ∫ ω, 1 - (f ω).re ∂P = 0 := by
    erw [integral_sub (integrable_const _) hi.re,integral_const,probReal_univ,one_smul,integral_re hi,I]
    simp
  have K := (integral_eq_zero_iff_of_nonneg hn ((integrable_const _).sub hi.re)).mp J
  filter_upwards [K] with ω hw
  have hr : (f ω).re = 1 := (sub_eq_zero.mp hw).symm
  have hj : (f ω).im = 0 := by
    have e := Complex.normSq_eq_norm_sq (f ω)
    rw [Complex.normSq_apply,hr,he] at e
    nlinarith
  have hf : f ω = 1 := Complex.ext hr hj
  apply mul_left_cancel₀ (show conj (detPath X 0 ω) ≠ 0 from
    left_ne_zero_of_mul_eq_one (det_unit (X 0 ω)))
  exact hf.trans (det_unit (X 0 ω)).symm

open TopologicalSpace
theorem det_constant (p : ContinuousFrame P ℱ X) (h : MatrixProblem horizontalDir P ℱ X) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → (X t ω : Mat n).det = (X 0 ω : Mat n).det := by
  filter_upwards [p.paths,ae_all_iff.mpr (fun k => det_fixed p h (denseSeq ℝ≥0 k).val_nonneg)]
    with ω hw he
  have hc : Continuous (fun t : ℝ≥0 => (X t ω : Mat n).det) :=
    ((det_smooth n).continuous.comp continuous_subtypeVal).comp
      (hw.comp_continuous NNReal.continuous_coe fun t => t.val_nonneg)
  have H := (denseRange_denseSeq ℝ≥0).equalizer hc
    (continuous_const (y := (X 0 ω : Mat n).det)) (funext he)
  exact fun t ht => congrFun H ⟨t,ht⟩
end FlagAreas.Projective
