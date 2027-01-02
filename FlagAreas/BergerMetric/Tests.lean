module

public import FlagAreas.BergerMetric.Metric

/-! Extension of intrinsic sphere tests using stereographic charts. -/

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


def ambientChart (x : Sphere n) : E n → Model n :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (2*n-1)
    (ne_zero_of_mem_unit_sphere (-x))).repr ∘ stereoToFun (-x.val)

theorem ambient_smooth (x : Sphere n) : ContDiffAt ℝ 2 (ambientChart x) x.val := by
  let L : _ ≃ₗᵢ[ℝ] _ := (OrthonormalBasis.fromOrthogonalSpanSingleton
    (𝕜 := ℝ) (2*n-1) (ne_zero_of_mem_unit_sphere (-x))).repr
  have H : ContDiffAt ℝ 2 (stereoToFun (-x.val)) x.val := by
    apply contDiffOn_stereoToFun.contDiffAt
    apply ((innerSL ℝ (-x.val)).continuous.isOpen_preimage _ isOpen_ne).mem_nhds
    change inner ℝ (-x.val) x.val ≠ 1
    rw [inner_neg_left,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere x]
    norm_num
  exact L.contDiff.contDiffAt.comp _ H

theorem extend_near (h : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (x : Sphere n) :
    ∃ S ∈ 𝓝 x.val, ∃ g : E n → ℝ, ContDiffOn ℝ 2 g S ∧
      ∀ y : Sphere n, y.val ∈ S → g y.val = f y := by
  let e := chartAt (Model n) x
  have H := h x
  rw [contMDiffAt_iff,modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ] at H
  have G : ContDiffAt ℝ 2 (f ∘ e.symm) (ambientChart x x.val) := H.2
  obtain ⟨S,hS,hg⟩ := (G.comp x.val (ambient_smooth x)).contDiffOn le_rfl (by simp)
  obtain ⟨T,hT,hT'⟩ := isOpen_induced_iff.mp e.open_source
  have ht : x.val ∈ T := by
    change x ∈ Subtype.val ⁻¹' T
    rw [hT']
    exact mem_chart_source (Model n) x
  refine ⟨S ∩ T,inter_mem hS (hT.mem_nhds ht),_,hg.mono inter_subset_left,fun y hy => ?_⟩
  have hY : y ∈ e.source := by rw [← hT'];exact hy.2
  exact congrArg f (e.left_inv hY)


theorem extension (h : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    ∃ F : Row n → ℝ, ContDiff ℝ 2 F ∧ ∀ x : Sphere n, F (row x.val) = f x := by
  let t (a : E n) := {r : ℝ | ∀ x : Sphere n, x.val = a → r = f x}
  have ht (a : E n) : Convex ℝ (t a) := by
    intro x hx y hy c d _ _ hcd z hz
    rw [hx z hz,hy z hz,← add_smul,hcd,one_smul]
  have hl (a : E n) : ∃ S ∈ 𝓝 a, ∃ g : E n → ℝ, ContDiffOn ℝ 2 g S ∧
      ∀ y ∈ S, g y ∈ t y := by
    by_cases ha : a ∈ Sphere n
    · obtain ⟨S,hS,g,hg,H⟩ := extend_near h ⟨a,ha⟩
      exact ⟨S,hS,g,hg,fun _ hb U hu => by subst_vars;exact H U hb⟩
    exact ⟨_,(show IsClosed (Sphere n) from _root_.Metric.isClosed_sphere).isOpen_compl.mem_nhds ha,fun _ => 0,contDiffOn_const,
      fun y hy U hu => (hy (hu ▸ U.property)).elim⟩
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local J (n := 2)
    ht (fun a => by
      obtain ⟨S,hS,g,hg,H⟩ := hl a
      exact ⟨S,hS,g,contMDiffOn_iff_contDiffOn.mpr hg,H⟩)
  refine ⟨g ∘ (coords n).symm,(contMDiff_iff_contDiff.mp g.contMDiff).comp
    (coords n).symm.contDiff,fun x => ?_⟩
  exact hg _ x ((coords n).symm_apply_apply x.val).symm

theorem restrict (h : ContDiff ℝ 2 F) :
    ContMDiff I 𝓘(ℝ, ℝ) 2 (fun z : Sphere n => F (row z.val)) :=
  (contMDiff_iff_contDiff.mpr (h.comp (coords n).contDiff)).comp ((analytic n).of_le (by simp))

end FlagAreas.BergerMetric
