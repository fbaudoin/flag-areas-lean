module

public import FlagAreas.Riemann.Metric

/-! Invariance under the unitary action. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal FlagAreas.Atlas Manifold

@[expose] public noncomputable section

namespace FlagAreas.Riemann

open FlagAreas.Normal FlagAreas.Atlas
variable {n : ℕ} {A B : Mat n} {U V : Frame n} {W : FullFlag n} {x : Space n}

attribute [local instance high] matrixTopology

open Bundle ContinuousLinearMap
attribute [local instance] tanNormable
local notation "I" => 𝓘(ℝ, Space n)
local notation "J" => 𝓘(ℝ, Mat n)


theorem translate_smooth (U : Frame n) : ContMDiff I I ω (act U) := by
  intro W
  rw [contMDiffAt_iff,modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ]
  refine ⟨(act_cont U).continuousAt,?_⟩
  change ContDiffAt ℝ ω (fun x => localChart (rep (act U W)) (act U
    (flag (rep W * frame x)))) (chartAt (Space n) W W)
  rw [preferred_zero]
  simp only [act_flag,← mul_assoc]
  refine overlap_smooth (U * rep W) (rep (act U W)) (domain_zero n) ?_
  change flag (U * rep W * frame 0) ∈ _
  rw [frame_zero,mul_one]
  have H := center (rep (act U W))
  rw [flag_rep] at H
  exact H

theorem line_act (j : Fin n) (U : Frame n) (W : FullFlag n) :
    line j (act U W) = conjugate U (line j W) := by
  obtain ⟨V,rfl⟩ := flag_surjective W
  rw [act_flag,line_flag,line_flag]
  change ((U : Mat n) * (V : Mat n)) * axis j * ((U : Mat n) * (V : Mat n))ᴴ = _
  simp only [conjugate,conjTranspose_mul,mul_assoc]

def rotate (U : Frame n) : Mat n →L[ℝ] Mat n :=
  ((ContinuousLinearMap.mul ℝ (Mat n)).flip (U : Mat n)ᴴ).comp
    (ContinuousLinearMap.mul ℝ (Mat n) U)

theorem push_act (j : Fin n) (U : Frame n) (W : FullFlag n) (v : Tangent W) :
    push j (act U W) (mfderiv I I (act U) W v) = conjugate U (push j W v) := by
  have he : line j ∘ act U = rotate U ∘ line j := funext (line_act j U)
  have hg : ContMDiff J J ω (rotate U) := contMDiff_iff_contDiff.mpr (rotate U).contDiff
  have H := mfderiv_comp_apply W ((line_smooth j).mdifferentiableAt (by simp))
    ((translate_smooth U).mdifferentiableAt (by simp)) v
  rw [he,mfderiv_comp_apply W (hg.mdifferentiableAt (by simp))
    ((line_smooth j).mdifferentiableAt (by simp)),mfderiv_eq_fderiv,
    (rotate U).hasFDerivAt.fderiv] at H
  exact H.symm



theorem invariant (U : Frame n) (W : FullFlag n) (v w : Tangent W) :
    inner ℝ (mfderiv I I (act U) W v) (mfderiv I I (act U) W w) = inner ℝ v w := by
  rw [inner_eq,inner_eq,← form_apply,← form_apply]
  simp [form,pull_apply,push_act,conjugate_trace]

theorem norm_act (U : Frame n) (W : FullFlag n) (v : Tangent W) :
    ‖mfderiv I I (act U) W v‖ = ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq,invariant,
    real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

open scoped ENNReal
open MeasureTheory Manifold

theorem lengths (U : Frame n) {γ : ℝ → FullFlag n} {a b : ℝ}
    (h : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) :
    pathELength I (act U ∘ γ) a b = pathELength I γ a b := by
  rw [pathELength_eq_lintegral_mfderiv_Ioo,pathELength_eq_lintegral_mfderiv_Ioo]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hm := (h t (Ioo_subset_Icc_self ht)).contMDiffAt (Icc_mem_nhds ht.1 ht.2)
  dsimp only
  rw [mfderiv_comp_apply t ((translate_smooth U).mdifferentiableAt (by simp))
    (hm.mdifferentiableAt (by simp))]
  rw [eNorm_eq_nnNorm,eNorm_eq_nnNorm,ENNReal.coe_inj]
  apply NNReal.coe_injective
  exact norm_act U (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)



theorem contract (U : Frame n) (W Y : FullFlag n) :
    edist (act U W) (act U Y) ≤ edist W Y := by
  rw [IsRiemannianManifold.out («I» := I),IsRiemannianManifold.out («I» := I)]
  by_contra! h
  obtain ⟨γ,h0,h1,hγ,hl⟩ := exists_lt_of_riemannianEDist_lt h
  have H : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (act U ∘ γ) (Icc 0 1) :=
    ((translate_smooth U).of_le (by simp)).comp_contMDiffOn hγ
  have G := riemannianEDist_le_pathELength H (congrArg (act U) h0) (congrArg (act U) h1)
    zero_le_one
  rw [lengths U hγ] at G
  exact hl.not_ge G

theorem isometry (U : Frame n) : Isometry (act U) := by
  intro W Y
  exact le_antisymm (contract U W Y) (by simpa only [act_inv] using contract U⁻¹ (act U W) (act U Y))

end FlagAreas.Riemann
