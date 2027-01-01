module

public import FlagAreas.Normal.Haar

/-! Skew-adjoint invariant vector fields and integration by parts on frames. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

theorem integrable {E : Type*} [NormedAddCommGroup E] {f : Frame n → E} (h : Continuous f) :
    Integrable f (haar n) :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem along_cont (h : ContDiff ℝ 1 F) (H : Mat n) : Continuous (along H F) :=
  (h.continuous_fderiv (by norm_num)).clm_apply (continuous_id.mul continuous_const)

theorem along_zero (hh : Skew H) (h : ContDiff ℝ 1 F) :
    (∫ U : Frame n, along H F U ∂haar n) = 0 := by
  have hc := (along_cont h H).comp (continuous_subtypeVal (p := fun M : Mat n => M ∈ Frame n))
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hf (t : ℝ) : Continuous (fun U : Frame n => F (flow U H t)) :=
    h.continuous.comp (continuous_subtypeVal.mul continuous_const)
  have he (t : ℝ) : Continuous (fun U : Frame n => along H F (flow U H t)) :=
    (along_cont h H).comp (continuous_subtypeVal.mul continuous_const)
  have K := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := haar n) (F := fun t U => F (flow U H t))
    (F' := fun t U => along H F (flow U H t))
    (bound := fun _ => C) (univ_mem (f := 𝓝 (0:ℝ)))
    (.of_forall fun t => (hf t).aestronglyMeasurable) (integrable (hf 0))
    (he 0).aestronglyMeasurable
    (.of_forall fun U t _ => hC ⟨flow U H t,flow_unitary _ hh _⟩ trivial)
    (integrable_const _) (.of_forall fun U t _ =>
      ((h.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (flow_deriv U H t)))
  have hd := K.2
  simp only [integral_flow hh,flow_zero] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem leibniz (U : Frame n) (H : Mat n)
    (h : ContDiff ℝ 1 F) (k : ContDiff ℝ 1 G) :
    along H (fun M => F M * G M) U = along H F U * G U + F U * along H G U := by
  have hf := (h.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 (flow_deriv U H 0)
  have hg := (k.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 (flow_deriv U H 0)
  have K := (hf.mul hg).deriv
  have he := deriv_flow_test U H 0 ((h.mul k).differentiable (by norm_num))
  rw [flow_zero] at he
  refine he.symm.trans ?_
  simpa only [Function.comp_apply,Pi.mul_apply,flow_zero,along] using! K

theorem parts (hh : Skew H) (h : ContDiff ℝ 1 F) (k : ContDiff ℝ 1 G) :
    (∫ U : Frame n, F U * along H G U ∂haar n) =
      -(∫ U : Frame n, along H F U * G U ∂haar n) := by
  have K := along_zero hh (h.mul k)
  simp_rw [leibniz _ H h k] at K
  rw [integral_add (f := fun U : Frame n => along H F U * G U) (g := fun U : Frame n => F U * along H G U) (integrable (((along_cont h H).mul k.continuous).comp continuous_subtypeVal))
    (integrable ((h.continuous.mul (along_cont k H)).comp continuous_subtypeVal))] at K
  exact eq_neg_of_add_eq_zero_right K


def pairing (D : Directions n) (F G : Mat n → ℂ) (U : Frame n) :=
  ∑ i, ∑ j, along (D i j) F U * along (D i j) G U

def lap (D : Directions n) (F : Mat n → ℂ) (U : Frame n) :=
  2 * matrixOperator D F U

theorem lap_eq (D : Directions n) (h : ContDiff ℝ 2 F) (U : Frame n) :
    lap D F U = ∑ i, ∑ j, along (D i j) (along (D i j) F) U := by
  rw [lap,matrixOperator_eq D h U]
  ring

theorem pairing_cont (D : Directions n) (h : ContDiff ℝ 2 F) (k : ContDiff ℝ 2 G) :
    Continuous (pairing D F G) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    (((along_contDiff h _).continuous).mul (along_contDiff k _).continuous).comp continuous_subtypeVal

theorem green (D : Directions n) (hd : ∀ i j, Skew (D i j))
    (h : ContDiff ℝ 2 F) (k : ContDiff ℝ 2 G) :
    (∫ U : Frame n, F U * lap D G U ∂haar n) =
      -(∫ U : Frame n, pairing D F G U ∂haar n) := by
  let A (i j : Fin n) (U : Frame n) := F U * along (D i j) (along (D i j) G) U
  let B (i j : Fin n) (U : Frame n) := along (D i j) F U * along (D i j) G U
  have ha (i j : Fin n) : Continuous (A i j) :=
    (h.continuous.mul (along_cont (along_contDiff k _) _)).comp continuous_subtypeVal
  have hb (i j : Fin n) : Continuous (B i j) :=
    ((along_contDiff h _).continuous.mul (along_contDiff k _).continuous).comp continuous_subtypeVal
  simp only [lap_eq D k,Finset.mul_sum,pairing]
  rw [integral_finsetSum (f := fun i U => ∑ j, A i j U) _
        (fun i _ => integrable (continuous_finsetSum _ fun j _ => ha i j)),
      integral_finsetSum (f := fun i U => ∑ j, B i j U) _
        (fun i _ => integrable (continuous_finsetSum _ fun j _ => hb i j)),
      ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => integrable (ha i j)),
      integral_finsetSum _ (fun j _ => integrable (hb i j)),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => parts (hd i j) (h.of_le (by norm_num)) (along_contDiff k _)

end FlagAreas.Normal
