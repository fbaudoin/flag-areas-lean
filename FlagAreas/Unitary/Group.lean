module

public import FlagAreas.Unitary.Chart
public import FlagAreas.Riemann.Derivative
public import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! The analytic Lie group of unitary frames with its matrix inclusion. -/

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
scoped instance (priority := high) frameTopology (n : ℕ) : TopologicalSpace (Frame n) := inferInstance
attribute [local instance high] Riemann.matrixTopology


def matrix (U : Frame n) : Mat n := U

theorem agree (U : Frame n) :
    (fun x => matrix (U * frame x)) =ᶠ[𝓝 (0 : Lie n)] fun x => (U : Mat n) * lift x := by
  filter_upwards [isOpen_interior.mem_nhds (domain_zero n)] with x hx
  rw [← frame_eq hx]
  rfl

theorem analytic_matrix (n : ℕ) :
    ContMDiff 𝓘(ℝ, Lie n) 𝓘(ℝ, Mat n) ω (matrix (n := n)) := by
  intro U
  rw [contMDiffAt_iff,modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ]
  refine ⟨continuous_subtypeVal.continuousAt,?_⟩
  change ContDiffAt ℝ ω (fun x => matrix (U * frame x)) (localChart U U)
  rw [center_zero]
  have H : ContDiffAt ℝ ω (fun x : Lie n => (U : Mat n) * lift x) 0 :=
    contDiffAt_const.mul (lift_smooth (domain_zero n))
  exact H.congr_of_eventuallyEq (agree U)

theorem into {E H M : Type*} [TopologicalSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace H M] {K : ModelWithCorners ℝ E H} {f : M → Frame n}
    (h : ContMDiff K J ω (matrix ∘ f)) : ContMDiff K I ω f := by
  intro y
  have H := h y
  rw [contMDiffAt_iff] at H ⊢
  refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr H.1,?_⟩
  have G : ContDiffWithinAt ℝ ω (matrix ∘ f ∘ (extChartAt K y).symm) (range K)
      (extChartAt K y y) := H.2
  exact (read_smooth n).contDiffAt.comp_contDiffWithinAt _
    ((contDiffWithinAt_const (c := (↑(f y)⁻¹ : Mat n))).mul G)

theorem analytic_mul (n : ℕ) :
    ContMDiff (𝓘(ℝ, Lie n).prod 𝓘(ℝ, Lie n)) 𝓘(ℝ, Lie n) ω
      (fun p : Frame n × Frame n => p.1 * p.2) := by
  apply into
  have H : ContMDiff 𝓘(ℝ, Mat n × Mat n) 𝓘(ℝ, Mat n) ω
      (fun p : Mat n × Mat n => p.1 * p.2) := by
    exact contMDiff_iff_contDiff.mpr (contDiff_fst.mul contDiff_snd)
  exact H.comp (((analytic_matrix n).comp contMDiff_fst).prodMk_space
    ((analytic_matrix n).comp contMDiff_snd))

theorem analytic_inv (n : ℕ) :
    ContMDiff 𝓘(ℝ, Lie n) 𝓘(ℝ, Lie n) ω (fun U : Frame n => U⁻¹) := by
  apply into
  have H : ContMDiff 𝓘(ℝ, Mat n) 𝓘(ℝ, Mat n) ω (Riemann.adjoint n) :=
    contMDiff_iff_contDiff.mpr (Riemann.adjoint n).contDiff
  exact H.comp (analytic_matrix n)

scoped instance group (n : ℕ) : LieGroup 𝓘(ℝ, Lie n) ω (Frame n) where
  contMDiff_mul := analytic_mul n
  contMDiff_inv := analytic_inv n

end FlagAreas.Unitary
