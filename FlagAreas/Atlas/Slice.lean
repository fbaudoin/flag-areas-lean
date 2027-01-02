module

public import FlagAreas.Atlas.Align

/-! Local inverse coordinates on the positive diagonal slice. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Atlas

variable {n : ℕ} {A B : Mat n}

open FlagAreas.Normal
variable {U V : Frame n} {W : FullFlag n} {x : Space n}


def lift (x : Space n) : Mat n := 1 + (patch n).symm (x : Mat n)

@[simp] theorem lift_zero : lift (0 : Space n) = 1 := by simp [lift]

def domain (n : ℕ) := interior {x : Space n |
  (x : Mat n) ∈ (patch n).target ∧ ContDiffAt ℝ ω (patch n).symm (x : Mat n) ∧
  ∀ j, 0 < (lift x j j).re}

theorem domain_zero (n : ℕ) : (0 : Space n) ∈ domain n := by
  apply mem_interior_iff_mem_nhds.mpr
  have hc : Continuous (fun x : Space n => (x : Mat n)) := continuous_subtypeVal
  have hm := hc.tendsto 0
  have H := inverse_smooth n
  have hl : ContinuousAt (lift (n := n)) 0 :=
    continuousAt_const.add (H.continuousAt.comp (f := fun u : Space n => (u : Mat n)) hc.continuousAt)
  have he : ∀ j : Fin n, ∀ᶠ x in 𝓝 (0 : Space n), 0 < (lift x j j).re := by
    intro j
    have hg : ContinuousAt (fun x : Space n => (lift x j j).re) 0 :=
      Complex.continuous_re.continuousAt.comp
        ((continuous_id.matrix_elem j j).continuousAt.comp hl)
    exact hg.eventually (lt_mem_nhds (by simp))
  filter_upwards [hm ((patch n).open_target.mem_nhds (origin_target n)),
    hm.eventually (H.eventually (by simp)),eventually_all.mpr he] with x hx hx' hp
  exact ⟨hx,hx',hp⟩

theorem member (hx : x ∈ domain n) :
    (x : Mat n) ∈ (patch n).target ∧ ContDiffAt ℝ ω (patch n).symm (x : Mat n) ∧
    ∀ j, 0 < (lift x j j).re := interior_subset hx

theorem lift_smooth (hx : x ∈ domain n) : ContDiffAt ℝ ω lift x :=
  contDiffAt_const.add ((member hx).2.1.comp x (model n).subtypeL.contDiff.contDiffAt)

theorem lift_sub (hx : x ∈ domain n) :
    lift x - 1 ∈ (patch n).source ∧ straighten (lift x - 1) = x := by
  rw [lift,add_sub_cancel_left]
  exact ⟨(patch n).map_target (member hx).1,(patch n).right_inv (member hx).1⟩

theorem lift_unitary (hx : x ∈ domain n) : lift x ∈ unitaryGroup (Fin n) ℂ := by
  have H := (straighten_skew (lift x - 1)).mp (by rw [(lift_sub hx).2];exact skew_val x)
  simpa using H

theorem lift_aligned (hx : x ∈ domain n) : align (lift x) = lift x :=
  align_eq ((horizontal_iff (lift_unitary hx)).mp (by
    rw [(lift_sub hx).2];exact horiz_val x)) (member hx).2.2

open Classical in
def frame (x : Space n) : Frame n :=
  if h : x ∈ domain n then ⟨lift x,lift_unitary h⟩ else 1

theorem frame_eq (hx : x ∈ domain n) : (frame x : Mat n) = lift x := by
  unfold frame
  erw [dite_eq_left hx]

theorem frame_cont (n : ℕ) : ContinuousOn (frame (n := n)) (domain n) := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  exact ContinuousOn.congr (fun _ hx => (lift_smooth hx).continuousAt.continuousWithinAt)
    fun _ hx => frame_eq hx

theorem frame_good (hx : x ∈ domain n) : flag (frame x) ∈ good n := by
  apply (good_flag _).mpr
  intro j
  rw [frame_eq hx]
  exact fun h => (member hx).2.2 j |>.ne (by simp [h])

theorem section_frame (hx : x ∈ domain n) : sectionAt (flag (frame x)) = lift x := by
  rw [section_flag,frame_eq hx,lift_aligned hx]


def coord (W : FullFlag n) : Space n := project n (straighten (sectionAt W - 1))

theorem coord_cont : ContinuousOn (coord (n := n)) (good n) :=
  (project n).continuous.comp_continuousOn ((straighten_smooth n).continuous.comp_continuousOn
    (section_cont.sub continuousOn_const))

def base (n : ℕ) := good n ∩ (fun W => sectionAt W - 1) ⁻¹' (patch n).source ∩
  coord ⁻¹' domain n

theorem base_open (n : ℕ) : IsOpen (base n) :=
  (coord_cont.mono inter_subset_left).isOpen_inter_preimage
    ((section_cont.sub continuousOn_const).isOpen_inter_preimage (good_open n)
      (patch n).open_source) isOpen_interior

theorem coord_frame (hx : x ∈ domain n) : coord (flag (frame x)) = x := by
  rw [coord,section_frame hx,(lift_sub hx).2,project_val]

theorem frame_base (hx : x ∈ domain n) : flag (frame x) ∈ base n := by
  refine ⟨⟨frame_good hx,?_⟩,?_⟩
  · change sectionAt (flag (frame x)) - 1 ∈ (patch n).source
    rw [section_frame hx]
    exact (lift_sub hx).1
  · rw [mem_preimage,coord_frame hx];exact hx

theorem section_spec (hw : W ∈ good n) :
    ∃ V : Frame n, (V : Mat n) = sectionAt W ∧ flag V = W ∧ ∀ j, (V j j).im = 0 := by
  obtain ⟨U,rfl⟩ := flag_surjective W
  obtain ⟨V,hv,hf⟩ := aligned_frame hw
  refine ⟨V,by rw [section_flag,hv],hf.symm,fun j => ?_⟩
  rw [hv,align_diag,Complex.ofReal_im]

theorem frame_coord (hw : W ∈ base n) : flag (frame (coord W)) = W := by
  obtain ⟨V,hv,hf,hi⟩ := section_spec hw.1.1
  have hm : straighten (sectionAt W - 1) ∈ model n := by
    rw [← hv]
    exact ⟨(straighten_skew _).mpr (by simp [V.property]),(horizontal_iff V.property).mpr hi⟩
  have H : frame (coord W) = V := by
    apply Subtype.ext
    rw [frame_eq hw.2,lift,coord,project_eq hm]
    change 1 + (patch n).symm (patch n (sectionAt W - 1)) = _
    rw [(patch n).left_inv hw.1.2,add_sub_cancel,← hv]
  rw [H,hf]

@[simp] theorem frame_zero : frame (0 : Space n) = 1 :=
  Subtype.ext ((frame_eq (domain_zero n)).trans lift_zero)

theorem base_one (n : ℕ) : flag (1 : Frame n) ∈ base n := by
  simpa using frame_base (domain_zero n)

end FlagAreas.Atlas
