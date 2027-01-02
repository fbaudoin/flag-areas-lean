module

public import FlagAreas.Unitary.Metric

/-! Left and right translations preserve the trace metric. -/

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
attribute [local instance] tanNormable

theorem velocity_comp (f : Frame n → Frame n) (L : Mat n →L[ℝ] Mat n)
    (hf : ContMDiff I I ω f) (he : matrix ∘ f = L ∘ matrix)
    (V : Frame n) (v : Tangent V) :
    velocity (f V) (mfderiv I I f V v) = L (velocity V v) := by
  have hg : ContMDiff J J ω L := contMDiff_iff_contDiff.mpr L.contDiff
  have H := mfderiv_comp_apply V ((analytic_matrix n).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) v
  rw [he,mfderiv_comp_apply V (hg.mdifferentiableAt (by simp))
    ((analytic_matrix n).mdifferentiableAt (by simp)),mfderiv_eq_fderiv,
    L.hasFDerivAt.fderiv] at H
  exact H.symm

theorem velocity_left (U V : Frame n) (v : Tangent V) :
    velocity (U * V) (mfderiv I I (fun W => U * W) V v) = (U : Mat n) * velocity V v :=
  velocity_comp _ (ContinuousLinearMap.mul ℝ (Mat n) U)
    (contMDiff_const.mul contMDiff_id) rfl V v

theorem velocity_right (U V : Frame n) (v : Tangent V) :
    velocity (V * U) (mfderiv I I (fun W => W * U) V v) = velocity V v * (U : Mat n) :=
  velocity_comp _ ((ContinuousLinearMap.mul ℝ (Mat n)).flip U)
    (contMDiff_id.mul contMDiff_const) rfl V v

theorem left_invariant (U V : Frame n) (v w : Tangent V) :
    inner ℝ (mfderiv I I (fun W => U * W) V v) (mfderiv I I (fun W => U * W) V w) =
      inner ℝ v w := by
  have hu : (U : Mat n)ᴴ * U = 1 := U.property.1
  rw [inner_eq,inner_eq,← ambient_pair,← ambient_pair,velocity_left,velocity_left,
    conjTranspose_mul,mul_assoc,← mul_assoc (U : Mat n)ᴴ,hu,one_mul]

theorem right_invariant (U V : Frame n) (v w : Tangent V) :
    inner ℝ (mfderiv I I (fun W => W * U) V v) (mfderiv I I (fun W => W * U) V w) =
      inner ℝ v w := by
  have hu : (U : Mat n) * (U : Mat n)ᴴ = 1 := U.property.2
  rw [inner_eq,inner_eq,← ambient_pair,← ambient_pair,velocity_right,velocity_right,
    conjTranspose_mul,mul_assoc,Matrix.trace_mul_comm, mul_assoc, mul_assoc,hu,mul_one]

end FlagAreas.Unitary
