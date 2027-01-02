module

public import FlagAreas.BergerMetric.Tests
public import FlagAreas.Metric.Weak

/-! Intrinsic gradients for Berger metrics. -/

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

variable {f : Sphere n → ℝ} {F : Row n → ℝ}


attribute [local instance] tanNormable

def position (x : Sphere n) := row x.val

theorem differential (hF : ContDiff ℝ 2 F) (e : ∀ x : Sphere n, F (position x) = f x)
    (x : Sphere n) (v : Tangent x) :
    mvfderiv I f x v = fderiv ℝ F (position x) (velocity x v) := by
  have he : f = (F ∘ coords n) ∘ inclusion := funext fun y => (e y).symm
  have hg : ContMDiff J 𝓘(ℝ, ℝ) 2 (F ∘ coords n) :=
    contMDiff_iff_contDiff.mpr (hF.comp (coords n).contDiff)
  have H := mfderiv_comp_apply x (hg.mdifferentiableAt (by simp))
    ((analytic n).mdifferentiableAt (by simp)) v
  have K := ((hF.differentiable (by norm_num) (position x)).hasFDerivAt.comp x.val
    (coords n).hasFDerivAt).fderiv
  rw [mfderiv_eq_fderiv] at H
  rw [he]
  change mfderiv I 𝓘(ℝ, ℝ) ((F ∘ coords n) ∘ inclusion) x v = _
  rw [H]
  exact DFunLike.congr_fun K (mvfderiv I inclusion x v)

theorem gradient_exists (b : ℝ) (F : Row n → ℝ) (x : Sphere n) :
    ∃ v : Tangent x, velocity x v = Metric.gradient b F (position x) :=
  (tangent_iff x _).mpr (Metric.gradient_tangent b (sphere x) F)

def grad (b : ℝ) (h : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (x : Sphere n) :=
  (gradient_exists b (extension h).choose x).choose

theorem gradient_dual (hb : b ≠ 0) (h : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (x : Sphere n)
    (v : Tangent x) :
    letI := bundle n hb
    inner ℝ (grad b h x) v = mvfderiv I f x v := by
  let := bundle n hb
  obtain ⟨hF,e⟩ := (extension h).choose_spec
  rw [inner_eq hb,grad,(gradient_exists b (extension h).choose x).choose_spec,
    differential hF e]
  exact Metric.gradient_eval hb (sphere x) ((tangent_iff x _).mp ⟨v,rfl⟩) _


theorem gradient_velocity (hb : b ≠ 0) (h : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hF : ContDiff ℝ 2 F) (e : ∀ x : Sphere n, F (position x) = f x) (x : Sphere n) :
    velocity x (grad b h x) = Metric.gradient b F (position x) := by
  let := bundle n hb
  obtain ⟨v,hv⟩ := gradient_exists b F x
  suffices grad b h x = v by rw [this,hv]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left,gradient_dual hb h,differential hF e,inner_eq hb,hv,position,
    Metric.gradient_eval hb (sphere x) ((tangent_iff x _).mp ⟨_,rfl⟩),sub_self]

end FlagAreas.BergerMetric
