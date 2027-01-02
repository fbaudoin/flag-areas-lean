module

public import FlagAreas.Atlas.Manifold
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! The intrinsic C² tests are exactly the ambient tests of the normal martingale problem. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Atlas

variable {n : ℕ} {A B : Mat n}

open FlagAreas.Normal
variable {U V : Frame n} {W : FullFlag n} {x : Space n}

open scoped Manifold
variable {f : FullFlag n → ℂ}


theorem preferred_zero (W : FullFlag n) : chartAt (Space n) W W = 0 := by
  change localChart (rep W) W = 0
  simpa using center_zero (rep W)

theorem at_iff (W : FullFlag n) :
    ContMDiffAt 𝓘(ℝ, Space n) 𝓘(ℝ, ℂ) 2 f W ↔
      ContinuousAt f W ∧ ContDiffAt ℝ 2 (fun x => f (flag (rep W * frame x))) 0 := by
  rw [contMDiffAt_iff,modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ]
  change ContinuousAt f W ∧ ContDiffAt ℝ 2 (fun x => f (flag (rep W * frame x)))
    (chartAt (Space n) W W) ↔ _
  rw [preferred_zero]

theorem intrinsic (h : Smooth f) :
    ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ, ℂ) 2 f := by
  intro W
  refine (at_iff W).mpr ⟨((quotient_map n).continuous_iff.mpr h.continuous).continuousAt,?_⟩
  have H : ContDiffAt ℝ 2 (fun x : Space n => (rep W : Mat n) * lift x) 0 :=
    contDiffAt_const.mul ((lift_smooth (domain_zero n)).of_le (by simp))
  refine (h.regular.contDiffAt.comp _ H).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_interior.mem_nhds (domain_zero n)] with x hx
  rw [← h.eval,Function.comp_apply,← frame_eq hx]
  rfl



def ambient (U : Frame n) (A : Mat n) := read ((↑U⁻¹ : Mat n) * A)

theorem ambient_flag (U V : Frame n) : ambient U V = localChart U (flag V) := by
  change _ = coord (act U⁻¹ (flag V))
  rw [act_flag,read_flag]
  rfl

theorem ambient_smooth (h : flag V ∈ (localChart U).source) :
    ContDiffAt ℝ ω (ambient U) (V : Mat n) := by
  have H : act U⁻¹ (flag V) ∈ good n := h.1.1
  rw [act_flag] at H
  exact (read_smooth H).comp (V : Mat n)
    (show ContDiffAt ℝ ω (fun A => (↑U⁻¹ : Mat n) * A) (V : Mat n) from
      contDiffAt_const.mul contDiffAt_id)

theorem extend_near (h : ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ, ℂ) 2 f) (V : Frame n) :
    ∃ S ∈ 𝓝 (V : Mat n), ∃ g : Mat n → ℂ, ContDiffOn ℝ 2 g S ∧
      ∀ U : Frame n, (U : Mat n) ∈ S → g U = f (flag U) := by
  let W := flag V
  let e := localChart (rep W)
  have he : flag V ∈ e.source := by simpa [e, W] using center (rep W)
  have hz : ambient (rep W) V = 0 := (ambient_flag _ _).trans (preferred_zero W)
  have H := ((at_iff W).mp (h W)).2
  rw [← hz] at H
  have hg := H.comp _ ((ambient_smooth he).of_le (by simp))
  obtain ⟨S,hS,hg'⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨T,hT,hT'⟩ := isOpen_induced_iff.mp (e.open_source.preimage (flag_continuous n))
  have ht : (V : Mat n) ∈ T := by
    change V ∈ Subtype.val ⁻¹' T
    rw [hT']
    exact he
  refine ⟨S ∩ T,inter_mem hS (hT.mem_nhds ht),_,hg'.mono inter_subset_left,fun U hu => ?_⟩
  have hU : flag U ∈ e.source := by
    change U ∈ flag ⁻¹' e.source
    rw [← hT']
    exact hu.2
  rw [Function.comp_apply,ambient_flag]
  exact congrArg f (e.left_inv hU)


theorem closed_frames (n : ℕ) : IsClosed (range (fun U : Frame n => (U : Mat n))) :=
  (isCompact_range (continuous_subtypeVal (p := fun A : Mat n =>
    A ∈ unitaryGroup (Fin n) ℂ))).isClosed

local instance (priority := high) matTopology (n : ℕ) : TopologicalSpace (Mat n) := normTopology (Mat n)

theorem extrinsic (h : ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ, ℂ) 2 f) : Smooth f := by
  let t (A : Mat n) := {z : ℂ | ∀ U : Frame n, (U : Mat n) = A → z = f (flag U)}
  have ht (A : Mat n) : Convex ℝ (t A) := by
    intro x hx y hy a b _ _ hab U hu
    rw [hx U hu,hy U hu,← add_smul,hab,one_smul]
  have hl (A : Mat n) : ∃ S ∈ 𝓝 A, ∃ g : Mat n → ℂ, ContDiffOn ℝ 2 g S ∧
      ∀ B ∈ S, g B ∈ t B := by
    by_cases ha : A ∈ range (fun U : Frame n => (U : Mat n))
    · obtain ⟨V,rfl⟩ := ha
      obtain ⟨S,hS,g,hg,H⟩ := extend_near h V
      exact ⟨S,hS,g,hg,fun _ hb U hu => by subst_vars;exact H U hb⟩
    have hc := closed_frames n
    exact ⟨_,hc.isOpen_compl.mem_nhds ha,fun _ => 0,contDiffOn_const,
      fun _ hb U hu => (hb ⟨U,hu⟩).elim⟩
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, Mat n) (n := 2)
    ht (fun A => by
      obtain ⟨S,hS,g,hg,H⟩ := hl A
      exact ⟨S,hS,g,contMDiffOn_iff_contDiffOn.mpr hg,H⟩)
  exact ⟨g,contMDiff_iff_contDiff.mp g.contMDiff,fun U => hg U U rfl⟩

theorem smooth_iff : Smooth f ↔ ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ, ℂ) 2 f :=
  ⟨intrinsic,extrinsic⟩


open MeasureTheory
open scoped NNReal

/-- The martingale problem can equivalently quantify over intrinsic C² functions. -/
theorem problem_iff {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → FullFlag n} :
    Normal.Problem P ℱ X ↔
      ∀ (f : FullFlag n → ℂ) (h : ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ, ℂ) 2 f),
        LocalTest P ℱ (fun t x => f (X t x))
          (fun t x => (extrinsic h).laplacian (X t x) / 2) :=
  ⟨fun p f h => p f (extrinsic h),fun p f h => p f (intrinsic h)⟩

end FlagAreas.Atlas
