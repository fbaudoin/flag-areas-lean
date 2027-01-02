module

public import FlagAreas.Unitary.Group

/-! Extension of intrinsic twice continuously differentiable unitary tests. -/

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


variable {f : Frame n → ℂ}

def ambient (U : Frame n) (A : Mat n) := read ((↑U⁻¹ : Mat n) * A)

theorem ambient_smooth (U : Frame n) : ContDiff ℝ ω (ambient U) :=
  (read_smooth n).comp (contDiff_const.mul contDiff_id)

theorem restrict {F : Mat n → ℂ} (h : ContDiff ℝ 2 F) :
    ContMDiff I 𝓘(ℝ, ℂ) 2 (F ∘ matrix) :=
  (contMDiff_iff_contDiff.mpr h).comp ((analytic_matrix n).of_le (by simp))

theorem extend_near (h : ContMDiff I 𝓘(ℝ, ℂ) 2 f) (V : Frame n) :
    ∃ S ∈ 𝓝 (V : Mat n), ∃ g : Mat n → ℂ, ContDiffOn ℝ 2 g S ∧
      ∀ U : Frame n, (U : Mat n) ∈ S → g U = f U := by
  have H := h V
  rw [contMDiffAt_iff,modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ] at H
  have G : ContDiffAt ℝ 2 (fun x => f (V * frame x)) (ambient V V) := H.2
  have hg := G.comp (V : Mat n) ((ambient_smooth V).contDiffAt.of_le (by simp))
  obtain ⟨S,hS,hg'⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨T,hT,hT'⟩ := isOpen_induced_iff.mp (localChart V).open_source
  have ht : (V : Mat n) ∈ T := by
    change V ∈ Subtype.val ⁻¹' T
    rw [hT']
    exact center V
  refine ⟨S ∩ T,inter_mem hS (hT.mem_nhds ht),_,hg'.mono inter_subset_left,fun U hu => ?_⟩
  have hU : U ∈ (localChart V).source := by rw [← hT'];exact hu.2
  exact congrArg f ((localChart V).left_inv hU)

theorem extend (h : ContMDiff I 𝓘(ℝ, ℂ) 2 f) :
    ∃ F : Mat n → ℂ, ContDiff ℝ 2 F ∧ ∀ U : Frame n, F U = f U := by
  let t (A : Mat n) := {z : ℂ | ∀ U : Frame n, (U : Mat n) = A → z = f U}
  have ht (A : Mat n) : Convex ℝ (t A) := by
    intro x hx y hy a b _ _ hab U hu
    rw [hx U hu,hy U hu,← add_smul,hab,one_smul]
  have hl (A : Mat n) : ∃ S ∈ 𝓝 A, ∃ g : Mat n → ℂ, ContDiffOn ℝ 2 g S ∧
      ∀ B ∈ S, g B ∈ t B := by
    by_cases ha : A ∈ range (fun U : Frame n => (U : Mat n))
    · obtain ⟨V,rfl⟩ := ha
      obtain ⟨S,hS,g,hg,H⟩ := extend_near h V
      exact ⟨S,hS,g,hg,fun _ hb U hu => by subst_vars;exact H U hb⟩
    have hc := Atlas.closed_frames n
    exact ⟨_,hc.isOpen_compl.mem_nhds ha,fun _ => 0,contDiffOn_const,
      fun _ hb U hu => (hb ⟨U,hu⟩).elim⟩
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, Mat n) (n := 2)
    ht (fun A => by
      obtain ⟨S,hS,g,hg,H⟩ := hl A
      exact ⟨S,hS,g,contMDiffOn_iff_contDiffOn.mpr hg,H⟩)
  exact ⟨g,contMDiff_iff_contDiff.mp g.contMDiff,fun U => hg U U rfl⟩

end FlagAreas.Unitary
