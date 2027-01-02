module

public import FlagAreas.BergerMetric.Tangent

/-! Scale the Hopf direction, leaving the round orthogonal complement unchanged. -/

open Filter Topology Set FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff Manifold RealInnerProductSpace

@[expose] public noncomputable section

namespace FlagAreas.BergerMetric

open Surface (E Sphere row)
open FlagAreas.Metric (dot)
variable {n : ℕ} [NeZero n] {b : ℝ}


local notation "I" => 𝓘(ℝ, Model n)
local notation "J" => 𝓘(ℝ, E n)

open Bundle ContinuousLinearMap


omit [NeZero n] in
def hopf (n : ℕ) : E n →L[ℝ] E n :=
  Complex.I • ContinuousLinearMap.id ℝ (E n)

def scale (b : ℝ) (x : E n) : E n →L[ℝ] E n :=
  ContinuousLinearMap.id ℝ _ + (b⁻¹ - 1) •
    (innerSL ℝ (hopf n x)).smulRight (hopf n x)

omit [NeZero n] in
theorem scale_apply (b : ℝ) (x v : E n) :
    scale b x v = v + ((b⁻¹ - 1) * inner ℝ v (hopf n x)) • (hopf n x) := by
  simp [scale,real_inner_comm v,mul_smul]

omit [NeZero n] in
theorem scale_smooth (b : ℝ) (n : ℕ) : ContDiff ℝ ω (scale (n := n) b) := by
  unfold scale
  exact contDiff_const.add ((contDiff_const (c := b⁻¹ - 1)).smul
    (((innerSL ℝ).contDiff.comp (hopf n).contDiff).smulRight (hopf n).contDiff))

omit [NeZero n] in
theorem sphere (x : Sphere n) : Berger.OnSphere (row x.val) := by
  have H := real_inner x.val x.val
  rw [real_inner_self_eq_norm_sq,Metric.dot_self] at H
  simpa [Berger.OnSphere,norm_eq_of_mem_sphere x] using H.symm

omit [NeZero n] in
theorem scale_inner (b : ℝ) (x : Sphere n) (v w : E n) :
    inner ℝ (scale b x.val v) (scale b x.val w) =
      Metric.metric b (row x.val) (row v) (row w) := by
  have H : inner ℝ (hopf n x.val) (hopf n x.val) = 1 := by
    rw [real_inner]
    exact Metric.hopf_unit (sphere x)
  rw [scale_apply,scale_apply,inner_add_left,inner_add_right,inner_add_right,
    real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
    H,real_inner_comm (hopf n x.val) w]
  simp only [real_inner]
  change _ = dot (row v) (row w) + ((b^2)⁻¹-1) * dot (row v) (row (hopf n x.val)) *
    dot (row w) (row (hopf n x.val))
  rw [← inv_pow,Metric.dot_comm (row (hopf n x.val)) (row w)]
  ring

end FlagAreas.BergerMetric
