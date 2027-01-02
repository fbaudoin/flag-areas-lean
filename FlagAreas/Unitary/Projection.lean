module

public import FlagAreas.Unitary.Metric

/-! The projection to nested flags and its derivative on each line. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal FlagAreas.Atlas Manifold

@[expose] public noncomputable section

namespace FlagAreas.Unitary

variable {n : ℕ} {A B : Mat n} {U V : Frame n}
open Atlas (straighten patch straighten_skew straighten_smooth straighten_deriv
  patch_apply straighten_zero inverse_smooth inverse_zero origin_target origin)

variable {x : Lie n}

local notation "I" => 𝓘(ℝ, Lie n)
local notation "J" => 𝓘(ℝ, Mat n)
attribute [local instance high] Riemann.matrixTopology

open Bundle
open Normal (rep flag_continuous flag_rep)
open scoped FlagAreas.Riemann
attribute [local instance] tanNormable Riemann.tanNormable
local notation "K" => 𝓘(ℝ, Atlas.Space n)


theorem analytic_flag (n : ℕ) :
    ContMDiff 𝓘(ℝ, Lie n) 𝓘(ℝ, Atlas.Space n) ω (flag (n := n)) := by
  intro U
  rw [contMDiffAt_iff,modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ]
  refine ⟨(flag_continuous n).continuousAt,?_⟩
  change ContDiffAt ℝ ω (fun x => Atlas.localChart (rep (flag U)) (flag (U * frame x)))
    (localChart U U)
  rw [center_zero]
  have he : flag U ∈ (Atlas.localChart (rep (flag U))).source := by
    simpa using Atlas.center (rep (flag U))
  have hm : ContDiffAt ℝ ω (fun x => matrix (U * frame x)) 0 :=
    (contDiffAt_const.mul (lift_smooth (domain_zero n))).congr_of_eventuallyEq (agree U)
  have H := Atlas.ambient_smooth he
  simp only [← Atlas.ambient_flag]
  have h : ContDiffAt ℝ ω (Atlas.ambient (rep (flag U))) (matrix (U * frame 0)) := by
    rw [frame_zero,mul_one]
    exact H
  exact h.comp (f := fun x => matrix (U * frame x)) 0 hm

def projectT (U : Frame n) : Tangent U →L[ℝ] Atlas.Tangent (flag U) :=
  mfderiv I K flag U


open Riemann (line line_flag tensor axis adjoint tensor_smooth line_smooth conjugate bracket push)

theorem tensor_deriv (j : Fin n) (U : Frame n) (v : Tangent U) :
    fderiv ℝ (tensor j) (matrix U) (velocity U v) =
      conjugate U (bracket (body U v) j) := by
  have H := (hasFDerivAt_id (𝕜 := ℝ) (matrix U)).mul_const' (axis j)
  have F := H.mul' ((adjoint n).hasFDerivAt (x := matrix U))
  rw [show fderiv ℝ (tensor j) (matrix U) = _ from F.fderiv, velocity_eq]
  change ((U : Mat n) * axis j) * ((U : Mat n) * (body U v : Mat n))ᴴ +
    ((U : Mat n) * (body U v : Mat n) * axis j) * (U : Mat n)ᴴ = _
  rw [conjTranspose_mul,show (body U v : Mat n)ᴴ = -(body U v : Mat n) from skew_val _]
  simp only [conjugate,bracket,mul_sub,sub_mul,neg_mul,mul_neg,mul_assoc]
  abel

theorem push_flag (j : Fin n) (U : Frame n) (v : Tangent U) :
    push j (flag U) (projectT U v) = conjugate U (bracket (body U v) j) := by
  have he : line j ∘ flag = tensor j ∘ matrix := funext fun V => line_flag V j
  have hg : ContMDiff J J ω (tensor j) := contMDiff_iff_contDiff.mpr (tensor_smooth j)
  have H := mfderiv_comp_apply U ((line_smooth j).mdifferentiableAt (by simp))
    ((analytic_flag n).mdifferentiableAt (by simp)) v
  rw [he,mfderiv_comp_apply U (hg.mdifferentiableAt (by simp))
    ((analytic_matrix n).mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at H
  exact H.symm.trans (tensor_deriv j U v)


theorem projected_pair (U : Frame n) (v w : Tangent U)
    (hv : Horizontal (body U v : Mat n)) (hw : Horizontal (body U w : Mat n)) :
    inner ℝ (projectT U v) (projectT U w) = inner ℝ v w := by
  rw [Riemann.inner_eq,← Riemann.form_apply,inner_eq]
  simp [Riemann.form,Riemann.pull_apply,push_flag]
  rw [inv_mul_eq_div]
  exact Riemann.speed_metric U ⟨body U v,skew_val _,hv⟩ ⟨body U w,skew_val _,hw⟩

end FlagAreas.Unitary
