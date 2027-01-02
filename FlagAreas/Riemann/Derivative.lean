module

public import FlagAreas.Riemann.Projection
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! The manifold derivatives of the ordered line projectors. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal FlagAreas.Atlas Manifold

@[expose] public noncomputable section

namespace FlagAreas.Riemann

open FlagAreas.Normal FlagAreas.Atlas
variable {n : ℕ} {A B : Mat n} {U V : Frame n} {W : FullFlag n} {x : Space n}

def adjoint (n : ℕ) : Mat n ≃L[ℝ] Mat n := starL' ℝ

local instance (priority := high) matrixTopology (n : ℕ) : TopologicalSpace (Mat n) :=
  normTopology (Mat n)


def tensor (j : Fin n) (A : Mat n) := A * axis j * Aᴴ

theorem tensor_smooth (j : Fin n) : ContDiff ℝ ω (tensor j) :=
  (contDiff_id.mul contDiff_const).mul (adjoint n).contDiff

theorem line_cont (j : Fin n) : Continuous (line j) := by
  apply (quotient_map n).continuous_iff.mpr
  simp only [Function.comp_def,line_flag]
  exact (tensor_smooth j).continuous.comp continuous_subtypeVal

def lifted (j : Fin n) (U : Frame n) (x : Space n) :=
  tensor j ((U : Mat n) * lift x)

theorem agree (j : Fin n) (U : Frame n) :
    (fun x => line j (flag (U * frame x))) =ᶠ[𝓝 (0 : Space n)] lifted j U := by
  filter_upwards [isOpen_interior.mem_nhds (domain_zero n)] with x hx
  rw [line_flag,lifted,← frame_eq hx]
  rfl

theorem line_smooth (j : Fin n) :
    ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ, Mat n) ω (line j) := by
  intro W
  rw [contMDiffAt_iff,modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ]
  refine ⟨(line_cont j).continuousAt,?_⟩
  change ContDiffAt ℝ ω (fun x => line j (flag (rep W * frame x))) (chartAt (Space n) W W)
  rw [preferred_zero]
  have H : ContDiffAt ℝ ω (lifted j (rep W)) 0 :=
    (tensor_smooth j).contDiffAt.comp _ (contDiffAt_const.mul (lift_smooth (domain_zero n)))
  exact H.congr_of_eventuallyEq (agree j _)

theorem lifted_deriv (j : Fin n) (U : Frame n) (x : Space n) :
    fderiv ℝ (lifted j U) 0 x = speed j U x := by
  have H := (lift_deriv n).const_mul (U : Mat n)
  have G := (adjoint n).hasFDerivAt.comp _ H
  have F := (H.mul_const' (axis j)).mul' G
  rw [show fderiv ℝ (lifted j U) 0 = _ from F.fderiv]
  change ((U : Mat n) * lift 0 * axis j) * ((U : Mat n) * (x : Mat n))ᴴ +
    ((U : Mat n) * (x : Mat n) * axis j) * ((U : Mat n) * lift 0)ᴴ = _
  rw [lift_zero,mul_one,conjTranspose_mul,show (x : Mat n)ᴴ = -(x : Mat n) from skew_val x]
  simp only [speed,conjugate,bracket,mul_sub,sub_mul,neg_mul,mul_neg,mul_assoc]
  abel

def dLine (j : Fin n) (W : FullFlag n) :=
  mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, Mat n) (line j) W

theorem dLine_eq (j : Fin n) (W : FullFlag n) (v : Tangent W) :
    tangentSpaceCastModel 𝓘(ℝ, Mat n) (line j W) (dLine j W v) =
      speed j (rep W) (body W v) := by
  rw [dLine,mfderiv,ite_eq_left ((line_smooth j).mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply,
    modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  change fderiv ℝ (fun y => line j (flag (rep W * frame y))) (chartAt (Space n) W W)
    (body W v) = _
  rw [preferred_zero,(agree j _).fderiv_eq,lifted_deriv]
