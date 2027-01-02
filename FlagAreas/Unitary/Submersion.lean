module

public import FlagAreas.Unitary.Kernel

/-! The projection to full flags is a Riemannian submersion. -/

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


def includeH (n : ℕ) : Atlas.Space n →ₗ[ℝ] Lie n :=
  Submodule.inclusion (show Atlas.model n ≤ algebra n from fun _ h => h.1)

def fromH (U : Frame n) : Atlas.Space n →ₗ[ℝ] Tangent U :=
  (body U).symm.toLinearEquiv.toLinearMap.comp (includeH n)

@[simp] theorem fromH_eq (U : Frame n) (x : Atlas.Space n) :
    (body U (fromH U x) : Mat n) = x := by
  change (body U ((body U).symm (includeH n x)) : Mat n) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem unique_zero (U : Frame n) (v : Tangent U)
    (h : Horizontal (body U v : Mat n)) (k : projectT U v = 0) : v = 0 := by
  have H := (normal_iff U v).mpr h v k
  exact inner_self_eq_zero.mp H

def changeBasis (U : Frame n) : Atlas.Space n →ₗ[ℝ] Atlas.Space n :=
  (Atlas.body (flag U)).toLinearEquiv.toLinearMap.comp
    ((projectT U).toLinearMap.comp (fromH U))

theorem bijective (U : Frame n) : Function.Bijective (changeBasis U) := by
  have H : Function.Injective (changeBasis U) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    change Atlas.body (flag U) (projectT U (fromH U x)) = 0 at h
    have hg := unique_zero U (fromH U x) (by rw [fromH_eq]; exact Atlas.horiz_val x)
      ((map_eq_zero_iff (Atlas.body (flag U)) (Atlas.body (flag U)).injective).mp h)
    apply Subtype.ext
    rw [← fromH_eq U x,hg,map_zero]
    rfl
  exact ⟨H,LinearMap.surjective_of_injective H⟩


def inverseH (U : Frame n) : Atlas.Tangent (flag U) →ₗ[ℝ] Tangent U :=
  (fromH U).comp ((LinearEquiv.ofBijective (changeBasis U) (bijective U)).symm.toLinearMap.comp
    (Atlas.body (flag U)).toLinearEquiv.toLinearMap)

theorem inverseH_horizontal (U : Frame n) (w : Atlas.Tangent (flag U)) :
    Horizontal (body U (inverseH U w) : Mat n) := by
  unfold inverseH
  rw [LinearMap.comp_apply,fromH_eq]
  exact Atlas.horiz_val _

@[simp] theorem project_inverseH (U : Frame n) (w : Atlas.Tangent (flag U)) :
    projectT U (inverseH U w) = w := by
  apply (Atlas.body (flag U)).injective
  exact (LinearEquiv.ofBijective (changeBasis U) (bijective U)).apply_symm_apply (Atlas.body (flag U) w)


theorem unique_lift (U : Frame n) (w : Atlas.Tangent (flag U)) :
    ∃! v : Tangent U, projectT U v = w ∧ Horizontal (body U v : Mat n) := by
  refine ⟨inverseH U w,⟨project_inverseH U w,inverseH_horizontal U w⟩,?_⟩
  rintro v ⟨hv,hh⟩
  apply sub_eq_zero.mp
  apply unique_zero
  · intro j
    rw [map_sub]
    change (body U v : Mat n) j j - (body U (inverseH U w) : Mat n) j j = 0
    rw [hh j,inverseH_horizontal U w j,sub_zero]
  · rw [map_sub,hv,project_inverseH,sub_self]

theorem lift_inner (U : Frame n) (v w : Atlas.Tangent (flag U)) :
    inner ℝ (inverseH U v) (inverseH U w) = inner ℝ v w := by
  simpa only [project_inverseH] using (projected_pair U _ _
    (inverseH_horizontal U v) (inverseH_horizontal U w)).symm

/-- Riemannian submersion in the differential formulation. -/
theorem submersion (U : Frame n) :
    Function.Surjective (projectT U) ∧
    ∀ v w : Tangent U,
      (∀ a, projectT U a = 0 → inner ℝ v a = 0) →
      (∀ a, projectT U a = 0 → inner ℝ w a = 0) →
      inner ℝ (projectT U v) (projectT U w) = inner ℝ v w :=
  ⟨fun w => ⟨_,project_inverseH U w⟩,fun v w hv hw =>
    projected_pair U v w ((normal_iff U v).mp hv) ((normal_iff U w).mp hw)⟩

end FlagAreas.Unitary
