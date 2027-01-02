module

public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-! Local Lipschitz bounds on inverse charts. The segment estimate follows
the proof of `eventually_riemannianEDist_le_edist_extChartAt` in mathlib
(Geometry/Manifold/Riemannian/Basic.lean, S. Gouëzel, Apache 2.0). -/

open Filter Topology Set Bundle Manifold Metric MeasureTheory
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace FlagAreas.Riemann

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M]

local notation "I" => 𝓘(ℝ, E)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace


set_option backward.isDefEq.respectTransparency false in
theorem inverse_lipschitz (x : M) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0, LipschitzOnWith C (extChartAt I x).symm
      (ball (extChartAt I x x) r) := by
  obtain ⟨C,_,hc⟩ := eventually_eNorm_mfderivWithin_symm_extChartAt_lt I x
  obtain ⟨r,hr,H⟩ : ∃ r > 0, ball (extChartAt I x x) r ∩ range I ⊆
      (extChartAt I x).target ∩ {y | ‖mfderivWithin I I (extChartAt I x).symm (range I) y‖ₑ < C} :=
    Metric.mem_nhdsWithin_iff.mp (inter_mem (extChartAt_target_mem_nhdsWithin x) hc)
  refine ⟨r,hr,C,?_⟩
  intro u hu v hv
  let η := ContinuousAffineMap.lineMap (R := ℝ) u v
  let γ := (extChartAt I x).symm ∘ η
  have hη : Icc 0 1 ⊆ η ⁻¹' ((extChartAt I x).target ∩
      {y | ‖mfderivWithin I I (extChartAt I x).symm (range I) y‖ₑ < C}) := by
    simp only [← image_subset_iff,ContinuousAffineMap.coe_lineMap_eq,
      ← segment_eq_image_lineMap,η]
    apply Subset.trans _ H
    exact ((convex_ball _ _).inter (I).convex_range).segment_subset ⟨hu,by simp⟩ ⟨hv,by simp⟩
  simp only [preimage_inter,subset_inter_iff] at hη
  have hs : ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 1) :=
    (contMDiff_iff_contDiff.mpr (ContinuousAffineMap.contDiff _)).contMDiffOn
  rw [IsRiemannianManifold.out («I» := I)]
  have he : riemannianEDist I ((extChartAt I x).symm u) ((extChartAt I x).symm v) ≤
      pathELength I γ 0 1 := by
    apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact (contMDiffOn_extChartAt_symm x).comp hs hη.1
    · simp [γ,η,ContinuousAffineMap.coe_lineMap_eq]
    · simp [γ,η,ContinuousAffineMap.coe_lineMap_eq]
  apply he.trans
  rw [← lintegral_fderiv_lineMap_eq_edist,pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have G : mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t =
      (mfderivWithin I I (extChartAt I x).symm (range I) (η t)) ∘L
      (mfderivWithin 𝓘(ℝ, ℝ) I η (Icc 0 1) t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (hη.1 ht)
    · exact hs.mdifferentiableOn one_ne_zero t ht
    · exact hη.1.trans (preimage_mono (extChartAt_target_subset_range x))
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have G₁ : mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t 1 =
      mfderivWithin I I (extChartAt I x).symm (range I) (η t)
        (mfderivWithin 𝓘(ℝ, ℝ) I η (Icc 0 1) t 1) := congr($G 1)
  rw [G₁]
  apply (ContinuousLinearMap.le_opENorm _ _).trans
  gcongr
  · exact (hη.2 ht).le
  · simp only [mfderivWithin_eq_fderivWithin]
    exact le_of_eq rfl

end FlagAreas.Riemann
