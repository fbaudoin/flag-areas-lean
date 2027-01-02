module

public import FlagAreas.Unitary.Model

/-! A left-translated analytic atlas on the unitary group. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal FlagAreas.Atlas Manifold

@[expose] public noncomputable section

namespace FlagAreas.Unitary

variable {n : ℕ} {A B : Mat n} {U V : Frame n}
open Atlas (straighten patch straighten_skew straighten_smooth straighten_deriv
  patch_apply straighten_zero inverse_smooth inverse_zero origin_target origin)

variable {x : Lie n}


def read (A : Mat n) := project n (straighten (A - 1))

theorem read_smooth (n : ℕ) : ContDiff ℝ ω (read (n := n)) :=
  (project n).contDiff.comp ((straighten_smooth n).comp (contDiff_id.sub contDiff_const))

theorem read_lift (hx : x ∈ domain n) : read (lift x) = x := by
  rw [read,(lift_sub hx).2,project_val]

def base (n : ℕ) := {V : Frame n | (V : Mat n) - 1 ∈ (patch n).source ∧ read V ∈ domain n}

theorem base_open (n : ℕ) : IsOpen (base n) :=
  ((patch n).open_source.preimage (continuous_subtypeVal.sub continuous_const)).inter
    (isOpen_interior.preimage ((read_smooth n).continuous.comp continuous_subtypeVal))

theorem base_one (n : ℕ) : (1 : Frame n) ∈ base n := by
  change (1 : Mat n) - 1 ∈ (patch n).source ∧ read (1 : Mat n) ∈ domain n
  simpa [read] using And.intro (origin n) (domain_zero n)

theorem frame_base (hx : x ∈ domain n) : frame x ∈ base n := by
  simp only [base,mem_ofPred,frame_eq hx,read_lift hx]
  exact ⟨(lift_sub hx).1,hx⟩

theorem frame_read (hv : V ∈ base n) : frame (read V) = V := by
  have H := (straighten_skew ((V : Mat n) - 1)).mpr (by simp)
  apply Subtype.ext
  rw [frame_eq hv.2,lift,read,project_eq H]
  change 1 + (patch n).symm (patch n ((V : Mat n) - 1)) = _
  rw [(patch n).left_inv hv.1,add_sub_cancel]

def localChart (U : Frame n) : OpenPartialHomeomorph (Frame n) (Lie n) where
  toFun V := read (U⁻¹ * V : Frame n)
  invFun x := U * frame x
  source := (U⁻¹ * ·) ⁻¹' base n
  target := domain n
  map_source' _ hv := hv.2
  map_target' x hx := by
    rw [mem_preimage,inv_mul_cancel_left]
    exact frame_base hx
  left_inv' V hv := by rw [frame_read hv,mul_inv_cancel_left]
  right_inv' x hx := by rw [inv_mul_cancel_left,frame_eq hx,read_lift hx]
  open_source := (base_open n).preimage (continuous_const.mul continuous_id)
  open_target := isOpen_interior
  continuousOn_toFun := ((read_smooth n).continuous.comp
    (continuous_subtypeVal.comp (continuous_const.mul continuous_id))).continuousOn
  continuousOn_invFun := continuousOn_const.mul (frame_cont n)

theorem center (U : Frame n) : U ∈ (localChart U).source := by
  change U⁻¹ * U ∈ base n
  rw [inv_mul_cancel]
  exact base_one n

@[simp] theorem center_zero (U : Frame n) : localChart U U = 0 := by
  have H := (localChart U).right_inv (show (0 : Lie n) ∈ (localChart U).target from domain_zero n)
  change localChart U (U * frame 0) = 0 at H
  simpa using H

scoped instance charts (n : ℕ) : ChartedSpace (Lie n) (Frame n) where
  atlas := range localChart
  chartAt := localChart
  mem_chart_source := center
  chart_mem_atlas _ := mem_range_self _

theorem overlap_smooth (U V : Frame n) (hx : x ∈ domain n) :
    ContDiffAt ℝ ω (fun y => localChart V ((localChart U).symm y)) x := by
  have H : ContDiffAt ℝ ω (fun y : Lie n => (↑V⁻¹ : Mat n) * ((U : Mat n) * lift y)) x :=
    contDiffAt_const.mul (contDiffAt_const.mul (lift_smooth hx))
  refine ((read_smooth n).contDiffAt.comp x H).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy
  rw [Function.comp_apply,← frame_eq hy]
  rfl

scoped instance analytic (n : ℕ) :
    IsManifold 𝓘(ℝ, Lie n) ω (Frame n) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨U,rfl⟩ ⟨V,rfl⟩ x hx
  exact (overlap_smooth U V hx.1.1).contDiffWithinAt

end FlagAreas.Unitary
