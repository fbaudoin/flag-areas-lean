module

public import FlagAreas.Unitary.Acceleration
public import FlagAreas.Unitary.Fiber

/-! Horizontal unitary geodesics project to geodesics in the line-projector embedding. -/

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
open scoped FlagAreas.Riemann
attribute [local instance] tanNormable Riemann.tanNormable
local notation "K" => 𝓘(ℝ, Atlas.Space n)

open Riemann (axis bracket conjugate push line axis_square axis_zero)


def projected (U : Frame n) (x : Lie n) (t : ℝ) := flag (exponential U x t)

theorem orbit_deriv (U : Frame n) (x : Lie n) (B : Mat n) (t : ℝ) :
    HasDerivAt (fun s => conjugate (exponential U x s) B)
      (conjugate (exponential U x t) ((x : Mat n) * B - B * x)) t := by
  have H := ((flow_deriv U x t).mul_const B).mul (adj_deriv (flow_deriv U x t))
  rw [conjTranspose_mul,show (x : Mat n)ᴴ = -(x : Mat n) from skew_val _,neg_mul,mul_neg,
    mul_assoc (flow U x t) (x : Mat n),mul_assoc (flow U x t) B,← mul_assoc B,
    ← mul_assoc (flow U x t) (B * (x : Mat n)),← sub_eq_add_neg,← sub_mul,← mul_sub] at H
  exact H

theorem projected_deriv (U : Frame n) (x : Lie n) (j : Fin n) :
    deriv (line j ∘ projected U x) =
      fun t => conjugate (exponential U x t) (bracket x j) := by
  have E : line j ∘ projected U x = fun t => conjugate (exponential U x t) (axis j) :=
    funext fun _ => Riemann.line_flag _ _
  rw [E]
  exact funext fun t => (orbit_deriv U x (axis j) t).deriv

structure FlagGeodesic (γ : ℝ → FullFlag n) : Prop where
  regular : ∀ j, Differentiable ℝ (line j ∘ γ)
  twice : ∀ j, Differentiable ℝ (deriv (line j ∘ γ))
  normal : ∀ t (v : Atlas.Tangent (γ t)),
    ∑ j, (deriv (deriv (line j ∘ γ)) t * push j (γ t) v).trace.re = 0


theorem projected_geodesic (U : Frame n) (x : Lie n) (hx : Horizontal (x : Mat n)) :
    FlagGeodesic (projected U x) := by
  constructor
  · intro j t
    have E : line j ∘ projected U x = fun t => conjugate (exponential U x t) (axis j) :=
      funext fun _ => Riemann.line_flag _ _
    rw [E]
    exact (orbit_deriv U x (axis j) t).differentiableAt
  · intro j t
    rw [projected_deriv]
    exact (orbit_deriv U x (bracket x j) t).differentiableAt
  · intro t v
    obtain ⟨w,rfl⟩ := (submersion (exponential U x t)).1 v
    have E (j : Fin n) : deriv (deriv (line j ∘ projected U x)) t =
        conjugate (exponential U x t) (second x j) := by
      rw [projected_deriv]
      exact (orbit_deriv U x (bracket x j) t).deriv
    simp_rw [E]
    change ∑ j, (conjugate (exponential U x t) (second x j) *
      push j (flag (exponential U x t)) (projectT _ w)).trace.re = 0
    simp_rw [push_flag,Riemann.conjugate_trace]
    rw [← Complex.re_sum,second_normal hx,Complex.zero_re]

def through (U : Frame n) (v : Atlas.Tangent (flag U)) :=
  projected U (body U (inverseH U v))

theorem through_geodesic (U : Frame n) (v : Atlas.Tangent (flag U)) :
    FlagGeodesic (through U v) :=
  projected_geodesic U _ (inverseH_horizontal U v)

theorem through_initial (U : Frame n) (v : Atlas.Tangent (flag U)) :
    through U v 0 = flag U ∧ ∀ j, deriv (line j ∘ through U v) 0 = push j (flag U) v := by
  refine ⟨by simp [through,projected],fun j => ?_⟩
  simp only [through,projected_deriv,exponential_zero,← push_flag,project_inverseH]

end FlagAreas.Unitary
