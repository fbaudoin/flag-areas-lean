module

public import FlagAreas.Unitary.Projection

/-! Vertical tangent vectors are precisely the diagonal phase directions. -/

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

open Riemann (axis bracket conjugate push)

def Diagonal (A : Mat n) := ∀ ⦃i j⦄, i ≠ j → A i j = 0

theorem bracket_zero : (∀ j, bracket A j = 0) ↔ Diagonal A := by
  constructor
  · intro h i j hij
    have H := congrArg (fun M : Mat n => M i j) (h j)
    simpa [bracket,axis,Matrix.mul_apply,Matrix.single_apply,Ne.symm hij] using H
  · intro h j
    ext i k
    by_cases hi : i = j <;> by_cases hk : k = j
    · subst i k
      simp [bracket,axis,Matrix.mul_apply,Matrix.single_apply]
    · subst i
      simp [bracket,axis,Matrix.mul_apply,Matrix.single_apply,(Ne.symm hk),h (Ne.symm hk)]
    · subst k
      simp [bracket,axis,Matrix.mul_apply,Matrix.single_apply,Ne.symm hi,h hi]
    · simp [bracket,axis,Matrix.mul_apply,Ne.symm hi,(Ne.symm hk)]

theorem kernel (U : Frame n) (v : Tangent U) :
    projectT U v = 0 ↔ Diagonal (body U v : Mat n) := by
  rw [← bracket_zero]
  constructor
  · intro h j
    have H := push_flag j U v
    rw [h,map_zero] at H
    have hu : (U : Mat n)ᴴ * U = 1 := U.property.1
    have G := congrArg (fun M : Mat n => (U : Mat n)ᴴ * M * (U : Mat n)) H.symm
    simp only [conjugate,mul_assoc,hu,mul_one,mul_zero,zero_mul] at G
    rwa [← mul_assoc,hu,one_mul] at G
  · intro h
    by_contra hv
    have H := Riemann.form_pos _ _ hv
    simp [Riemann.form,Riemann.pull_apply,push_flag,h,conjugate] at H


theorem normal_iff (U : Frame n) (v : Tangent U) :
    (∀ w : Tangent U, projectT U w = 0 → inner ℝ v w = 0) ↔
      Horizontal (body U v : Mat n) := by
  constructor
  · intro h
    apply (horizontal_iff (skew_val _)).mpr
    intro i
    have H : Skew (vertical i) := by simpa [direction] using direction_skew i i
    let x : Lie n := ⟨vertical i,H⟩
    have hx : Diagonal (x : Mat n) := by
      intro j k hjk
      change vertical i j k = 0
      by_cases hj : i = j
      · subst i
        simp [vertical,hjk]
      · simp [vertical,hj]
    have G := h ((body U).symm x) ((kernel _ _).mpr (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact hx))
    rw [inner_eq,pairing,ContinuousLinearEquiv.apply_symm_apply] at G
    exact G
  · intro h w hw
    have d := (kernel U w).mp hw
    rw [inner_eq,pairing,metric]
    have H : ((body U v : Mat n) * (body U w : Mat n)).trace = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      change ∑ j, (body U v : Mat n) i j * (body U w : Mat n) j i = 0
      apply Finset.sum_eq_zero
      intro j _
      by_cases e : j = i
      · simp [e,h i]
      · rw [d e,mul_zero]
    simp [H]

end FlagAreas.Unitary
