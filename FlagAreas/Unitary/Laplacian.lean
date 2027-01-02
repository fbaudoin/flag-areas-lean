module

public import FlagAreas.Unitary.Projected

/-! Geodesic formula for the flag Laplacian. -/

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

open Riemann (axis bracket conjugate push line axis_square axis_zero)


def generator (i j : Fin n) : Lie n := ⟨horizontalDir i j,horizontalDir_skew i j⟩

theorem generator_geodesic (U : Frame n) (i j : Fin n) :
    FlagGeodesic (projected U (generator i j)) :=
  projected_geodesic U _ (horizontalDir_horizontal i j)

theorem second_test {f : FullFlag n → ℂ} (h : Normal.Smooth f) (U : Frame n) (x : Lie n) :
    deriv (deriv (f ∘ projected U x)) 0 = along x (along x h.extensor) U := by
  have E : f ∘ projected U x = fun t => h.extensor (flow U x t) :=
    funext fun t => (h.eval (exponential U x t)).symm
  have H : deriv (fun t => h.extensor (flow U x t)) =
      fun t => along x h.extensor (flow U x t) :=
    funext fun t => deriv_flow_test U x t (h.regular.differentiable (by norm_num))
  rw [E,H,deriv_flow_test U x 0 ((along_contDiff h.regular x).differentiable (by norm_num)),
    flow_zero]

theorem laplacian {f : FullFlag n → ℂ} (h : Normal.Smooth f) (U : Frame n) :
    h.laplacian (flag U) =
      ∑ i, ∑ j, deriv (deriv (f ∘ projected U (generator i j))) 0 := by
  simp_rw [second_test h,h.lap_flag_eq,Normal.lap_eq _ h.regular]
  rfl


def initial (U : Frame n) (i j : Fin n) : Atlas.Tangent (flag U) :=
  projectT U ((body U).symm (generator i j))

theorem initial_speed (U : Frame n) (i j k : Fin n) :
    deriv (line k ∘ projected U (generator i j)) 0 = push k (flag U) (initial U i j) := by
  simp only [initial,projected_deriv,exponential_zero,push_flag,
    ContinuousLinearEquiv.apply_symm_apply]

def axes (U : Frame n) (p : Atlas.Off n) := initial U p.val.1 p.val.2

theorem axes_orthonormal (U : Frame n) : Orthonormal ℝ (axes U) := by
  rw [orthonormal_iff_ite]
  rintro ⟨⟨i,j⟩,hij⟩ ⟨⟨k,l⟩,hkl⟩
  have H (a b : Fin n) : Horizontal (body U ((body U).symm (generator a b)) : Mat n) := by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact horizontalDir_horizontal a b
  unfold axes initial
  rw [projected_pair U _ _ (H i j) (H k l),inner_eq,pairing,
    ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
  change i ≠ j at hij
  change k ≠ l at hkl
  simp [generator,horizontalDir,hij,hkl,metric_direction,Subtype.ext_iff]

theorem axes_span (U : Frame n) :
    Submodule.span ℝ (Set.range (axes U)) = ⊤ := by
  apply (axes_orthonormal U).linearIndependent.span_eq_top_of_card_eq_finrank'
  rw [Atlas.card_off,← Atlas.dimension]
  exact (Atlas.body (flag U)).toLinearEquiv.finrank_eq.symm


theorem geodesic_trace {f : FullFlag n → ℂ} (h : Normal.Smooth f) (U : Frame n) :
    h.laplacian (flag U) = ∑ p : Atlas.Off n,
      deriv (deriv (f ∘ projected U (generator p.val.1 p.val.2))) 0 := by
  let g (p : Fin n × Fin n) :=
    deriv (deriv (f ∘ projected U (generator p.1 p.2))) 0
  have H := Fintype.sum_subtype_add_sum_subtype (fun p : Fin n × Fin n => p.1 ≠ p.2) g
  have hz : ∑ p : {p : Fin n × Fin n // ¬ p.1 ≠ p.2}, g p = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨⟨i,j⟩,hp⟩ _
    have hij : i = j := not_not.mp hp
    subst j
    simp [g,second_test h,generator,horizontalDir,along]
  rw [hz,add_zero,Fintype.sum_prod_type] at H
  exact (laplacian h U).trans H.symm

end FlagAreas.Unitary
