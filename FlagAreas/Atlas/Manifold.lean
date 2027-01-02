module

public import FlagAreas.Atlas.Slice
public import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-! A real analytic atlas on nested full flags. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Atlas

variable {n : ℕ} {A B : Mat n}

open FlagAreas.Normal
variable {U V : Frame n} {W : FullFlag n} {x : Space n}


abbrev normTopology (E : Type*) [NormedAddCommGroup E] : TopologicalSpace E := inferInstance

scoped instance (priority := high) modelTopology (n : ℕ) : TopologicalSpace (Space n) := normTopology (Space n)

def localChart (U : Frame n) : OpenPartialHomeomorph (FullFlag n) (Space n) where
  toFun W := coord (act U⁻¹ W)
  invFun x := flag (U * frame x)
  source := act U⁻¹ ⁻¹' base n
  target := domain n
  map_source' _ hw := hw.2
  map_target' x hx := by
    rw [mem_preimage,act_flag,inv_mul_cancel_left]
    exact frame_base hx
  left_inv' W hw := by
    rw [← act_flag,frame_coord hw]
    simpa using act_inv U⁻¹ W
  right_inv' x hx := by
    rw [act_flag,inv_mul_cancel_left,coord_frame hx]
  open_source := (base_open n).preimage (act_cont _)
  open_target := isOpen_interior
  continuousOn_toFun := coord_cont.comp (act_cont _).continuousOn (fun _ hw => hw.1.1)
  continuousOn_invFun := (flag_continuous n).comp_continuousOn
    (continuousOn_const.mul (frame_cont n))

theorem center (U : Frame n) : flag U ∈ (localChart U).source := by
  change act U⁻¹ (flag U) ∈ base n
  rw [act_flag,inv_mul_cancel]
  exact base_one n

@[simp] theorem center_zero (U : Frame n) : localChart U (flag U) = 0 := by
  have H := (localChart U).right_inv (show (0 : Space n) ∈ (localChart U).target from domain_zero n)
  change localChart U (flag (U * frame 0)) = 0 at H
  simpa using H

scoped instance charts (n : ℕ) : ChartedSpace (Space n) (FullFlag n) where
  atlas := range localChart
  chartAt W := localChart (rep W)
  mem_chart_source W := by simpa using center (rep W)
  chart_mem_atlas W := mem_range_self _

def read (A : Mat n) : Space n := project n (straighten (align A - 1))

theorem read_flag (V : Frame n) : coord (flag V) = read V := by
  rw [coord,section_flag,read]

theorem read_smooth (h : flag V ∈ good n) : ContDiffAt ℝ ω read (V : Mat n) :=
  (project n).contDiff.contDiffAt.comp _ ((straighten_smooth n).contDiffAt.comp _
    ((align_smooth ((good_flag V).mp h)).sub contDiffAt_const))

theorem overlap (U V : Frame n) (x : Space n) :
    localChart V ((localChart U).symm x) =
      read ((↑V⁻¹ : Mat n) * ((U : Mat n) * (frame x : Mat n))) := by
  change coord (act V⁻¹ (flag (U * frame x))) = _
  rw [act_flag,read_flag]
  rfl

theorem overlap_smooth (U V : Frame n) (hx : x ∈ domain n)
    (hy : (localChart U).symm x ∈ (localChart V).source) :
    ContDiffAt ℝ ω (fun y => localChart V ((localChart U).symm y)) x := by
  have hg : act V⁻¹ (flag (U * frame x)) ∈ good n := hy.1.1
  rw [act_flag] at hg
  have hr := read_smooth hg
  change ContDiffAt ℝ ω read ((↑V⁻¹ : Mat n) * ((U : Mat n) * (frame x : Mat n))) at hr
  rw [frame_eq hx] at hr
  have H : ContDiffAt ℝ ω (fun y : Space n => (↑V⁻¹ : Mat n) * ((U : Mat n) * lift y)) x :=
    contDiffAt_const.mul (contDiffAt_const.mul (lift_smooth hx))
  refine (hr.comp x H).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy'
  rw [overlap,frame_eq hy']
  rfl

scoped instance analytic (n : ℕ) :
    IsManifold (modelWithCornersSelf ℝ (Space n)) ω (FullFlag n) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨U,rfl⟩ ⟨V,rfl⟩ x hx
  exact (overlap_smooth U V hx.1.1 hx.1.2).contDiffWithinAt
end FlagAreas.Atlas
