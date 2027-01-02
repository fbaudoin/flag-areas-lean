module

public import FlagAreas.BergerMetric.Metric

/-! Unitary rotations preserve all Berger metrics. -/

open Filter Topology Set FlagAreas.Geometry Matrix
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff Manifold RealInnerProductSpace

@[expose] public noncomputable section

namespace FlagAreas.BergerMetric

open Surface (E Sphere row)
open FlagAreas.Metric (dot)
variable {n : ℕ} [NeZero n] {b : ℝ}


local notation "I" => 𝓘(ℝ, Model n)
local notation "J" => 𝓘(ℝ, E n)

open Bundle ContinuousLinearMap

open scoped FlagAreas.Normal
open FlagAreas.Normal (rightIso)
attribute [local instance] tanNormable


def rotate (V : Frame n) := Surface.act (rightIso V)

omit [NeZero n] in
theorem inverse (V : Frame n) (x : Sphere n) : rotate V⁻¹ (rotate V x) = x :=
  Subtype.ext ((rightIso V).symm_apply_apply x.val)

theorem rotate_smooth (V : Frame n) : ContMDiff I I ω (rotate V) := by
  have H : ContMDiff J J ω (rightIso V) :=
    contMDiff_iff_contDiff.mpr (rightIso V).toContinuousLinearEquiv.contDiff
  exact (H.comp (analytic n)).codRestrict_sphere (n := 2*n-1) (fun x => (rotate V x).property)

def ambient (x : Sphere n) := mvfderiv I inclusion x

theorem rotated (V : Frame n) (x : Sphere n) (v : Tangent x) :
    ambient (rotate V x) (mfderiv I I (rotate V) x v) = rightIso V (ambient x v) := by
  let L := (rightIso V).toContinuousLinearEquiv.toContinuousLinearMap
  have he : inclusion ∘ rotate V = L ∘ inclusion := rfl
  have hg : ContMDiff J J ω L := contMDiff_iff_contDiff.mpr L.contDiff
  have H := mfderiv_comp_apply x ((analytic n).mdifferentiableAt (by simp))
    ((rotate_smooth V).mdifferentiableAt (by simp)) v
  rw [he,mfderiv_comp_apply x (hg.mdifferentiableAt (by simp))
    ((analytic n).mdifferentiableAt (by simp)),mfderiv_eq_fderiv,L.hasFDerivAt.fderiv] at H
  exact H.symm

omit [NeZero n] in
theorem hopf_rotate (V : Frame n) (z : E n) :
    hopf n (rightIso V z) = rightIso V (hopf n z) := by
  change WithLp.toLp 2 (Complex.I • (row z ᵥ* (V : Mat n))) =
    WithLp.toLp 2 ((Complex.I • row z) ᵥ* (V : Mat n))
  rw [Matrix.smul_vecMul]

omit [NeZero n] in
theorem scale_rotate (V : Frame n) (z v : E n) :
    scale b (rightIso V z) (rightIso V v) = rightIso V (scale b z v) := by
  rw [scale_apply,hopf_rotate,LinearIsometryEquiv.inner_map_map,scale_apply,map_add,map_smul]


theorem scaled_rotate (V : Frame n) (x : Sphere n) (v : Tangent x) :
    scaled b (rotate V x) (mfderiv I I (rotate V) x v) = rightIso V (scaled b x v) := by
  change scale b (rightIso V x.val) (ambient (rotate V x) (mfderiv I I (rotate V) x v)) = _
  rw [rotated,scale_rotate]
  rfl

theorem invariant (hb : b ≠ 0) (V : Frame n) (x : Sphere n) (v w : Tangent x) :
    letI := bundle n hb
    inner ℝ (mfderiv I I (rotate V) x v) (mfderiv I I (rotate V) x w) = inner ℝ v w := by
  change inner ℝ (scaled b _ (mfderiv I I (rotate V) x v))
    (scaled b _ (mfderiv I I (rotate V) x w)) = inner ℝ (scaled b x v) (scaled b x w)
  rw [scaled_rotate,scaled_rotate,LinearIsometryEquiv.inner_map_map]

theorem norm_rotate (hb : b ≠ 0) (V : Frame n) (x : Sphere n) (v : Tangent x) :
    letI := bundle n hb
    ‖mfderiv I I (rotate V) x v‖ = ‖v‖ := by
  let := bundle n hb
  rw [← Real.sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq,invariant hb,
    real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

end FlagAreas.BergerMetric
