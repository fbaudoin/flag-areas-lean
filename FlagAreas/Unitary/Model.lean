module

public import FlagAreas.Atlas.Velocity

/-! Local unitary coordinates on the full skew-Hermitian space. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal FlagAreas.Atlas Manifold

@[expose] public noncomputable section

namespace FlagAreas.Unitary

variable {n : ℕ} {A B : Mat n} {U V : Frame n}
open Atlas (straighten patch straighten_skew straighten_smooth straighten_deriv
  patch_apply straighten_zero inverse_smooth inverse_zero origin_target origin)


def algebra (n : ℕ) : Submodule ℝ (Mat n) where
  carrier := {A | Skew A}
  zero_mem' := by simp [Skew]
  add_mem' := by
    intro A B (ha : Aᴴ = -A) (hb : Bᴴ = -B)
    change Skew (A + B)
    simp [Skew,ha,hb,add_comm]
  smul_mem' := by
    intro c A (ha : Aᴴ = -A)
    change Skew (c • A)
    simp [Skew,ha]

abbrev Lie (n : ℕ) := ↥(algebra n)
variable {x : Lie n}

scoped instance (priority := high) lieTopology (n : ℕ) : TopologicalSpace (Lie n) :=
  Atlas.normTopology (Lie n)

def project (n : ℕ) : Mat n →L[ℝ] Lie n :=
  (algebra n).subtype.leftInverse.toContinuousLinearMap

@[simp] theorem project_val (x : Lie n) : project n x = x :=
  LinearMap.leftInverse_apply_of_inj (algebra n).ker_subtype x

theorem project_eq (h : Skew A) : (project n A : Mat n) = A :=
  congrArg Subtype.val (project_val (⟨A,h⟩ : Lie n))

theorem skew_val (x : Lie n) : Skew (x : Mat n) := x.property

def lift (x : Lie n) : Mat n := 1 + (patch n).symm (x : Mat n)

@[simp] theorem lift_zero : lift (0 : Lie n) = 1 := by simp [lift]

def domain (n : ℕ) := interior {x : Lie n |
  (x : Mat n) ∈ (patch n).target ∧ ContDiffAt ℝ ω (patch n).symm (x : Mat n)}

theorem domain_zero (n : ℕ) : (0 : Lie n) ∈ domain n := by
  apply mem_interior_iff_mem_nhds.mpr
  have hm := (algebra n).subtypeL.continuous.tendsto 0
  filter_upwards [hm ((patch n).open_target.mem_nhds (origin_target n)),
    hm.eventually ((inverse_smooth n).eventually (by simp))] with x hx hx'
  exact ⟨hx,hx'⟩

theorem member (hx : x ∈ domain n) :
    (x : Mat n) ∈ (patch n).target ∧ ContDiffAt ℝ ω (patch n).symm (x : Mat n) :=
  interior_subset hx

theorem lift_smooth (hx : x ∈ domain n) : ContDiffAt ℝ ω lift x :=
  contDiffAt_const.add ((member hx).2.comp x (algebra n).subtypeL.contDiff.contDiffAt)

theorem lift_deriv (n : ℕ) :
    HasFDerivAt lift (algebra n).subtypeL (0 : Lie n) := by
  have H := ((straighten_smooth n).contDiffAt.hasStrictFDerivAt
    (straighten_deriv n) (by simp)).to_localInverse.hasFDerivAt
  rw [straighten_zero] at H
  exact (H.comp (0 : Lie n) (algebra n).subtypeL.hasFDerivAt).const_add 1

theorem lift_sub (hx : x ∈ domain n) :
    lift x - 1 ∈ (patch n).source ∧ straighten (lift x - 1) = x := by
  rw [lift,add_sub_cancel_left]
  exact ⟨(patch n).map_target (member hx).1,(patch n).right_inv (member hx).1⟩

theorem lift_unitary (hx : x ∈ domain n) : lift x ∈ unitaryGroup (Fin n) ℂ := by
  have H := (straighten_skew (lift x - 1)).mp (by rw [(lift_sub hx).2];exact skew_val x)
  simpa using H

open Classical in
def frame (x : Lie n) : Frame n :=
  if h : x ∈ domain n then ⟨lift x,lift_unitary h⟩ else 1

theorem frame_eq (hx : x ∈ domain n) : (frame x : Mat n) = lift x := by
  unfold frame
  erw [dite_eq_left hx]

theorem frame_cont (n : ℕ) : ContinuousOn (frame (n := n)) (domain n) := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  exact ContinuousOn.congr (fun _ hx => (lift_smooth hx).continuousAt.continuousWithinAt)
    fun _ hx => frame_eq hx

@[simp] theorem frame_zero : frame (0 : Lie n) = 1 :=
  Subtype.ext ((frame_eq (domain_zero n)).trans lift_zero)

end FlagAreas.Unitary
