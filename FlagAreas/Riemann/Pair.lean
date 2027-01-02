module

public import FlagAreas.Riemann.Derivative
public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-! The trace pairing expressed globally as a sum of pullbacks. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal FlagAreas.Atlas Manifold

@[expose] public noncomputable section

namespace FlagAreas.Riemann

open FlagAreas.Normal FlagAreas.Atlas
variable {n : ℕ} {A B : Mat n} {U V : Frame n} {W : FullFlag n} {x : Space n}

attribute [local instance high] matrixTopology


open ContinuousLinearMap

def realTrace (n : ℕ) : Mat n →L[ℝ] ℝ :=
  Complex.reCLM.comp (Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap

def product (n : ℕ) : Mat n →L[ℝ] Mat n →L[ℝ] ℝ :=
  (compL ℝ (Mat n) (Mat n) ℝ (realTrace n)).comp (ContinuousLinearMap.mul ℝ (Mat n))

section
variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsNormableSpace ℝ E]

def pull (L : E →L[ℝ] Mat n) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((compL ℝ E (Mat n) ℝ).flip L).comp ((product n).comp L)

theorem pull_apply (L : E →L[ℝ] Mat n) (v w : E) :
    pull L v w = (L v * L w).trace.re := rfl

end

theorem pull_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] : ContDiff ℝ ω (pull (E := E) (n := n)) := by
  unfold pull
  exact ((compL ℝ E (Mat n) ℝ).flip.contDiff).clm_comp
    (contDiff_const.clm_comp contDiff_id)

def push (j : Fin n) (W : FullFlag n) : Tangent W →L[ℝ] Mat n :=
  (tangentSpaceCastModel 𝓘(ℝ, Mat n) (line j W)).toContinuousLinearMap.comp (dLine j W)

local instance tanNormable (W : FullFlag n) : IsNormableSpace ℝ (Tangent W) :=
  instIsNormableSpaceTangentSpace 𝓘(ℝ, Space n) W

def form (W : FullFlag n) : Tangent W →L[ℝ] Tangent W →L[ℝ] ℝ :=
  (1/4:ℝ) • ∑ j : Fin n, pull (push j W)

theorem form_apply (W : FullFlag n) (v w : Tangent W) :
    form W v w = pairing W v w := by
  simp [form,pull_apply,push,dLine_eq]
  rw [inv_mul_eq_div]
  exact speed_metric _ _ _



theorem form_symm (W : FullFlag n) (v w : Tangent W) :
    form W v w = form W w v := by
  rw [form_apply,form_apply,pairing_sum,pairing_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem form_pos (W : FullFlag n) (v : Tangent W) (hv : v ≠ 0) : 0 < form W v v :=
  (form_apply W v v).symm ▸ pairing_pos W hv

def components (W : FullFlag n) : Tangent W ≃L[ℝ] (Off n → ℝ) :=
  (body W).trans (parameters n).toContinuousLinearEquiv



theorem form_bounded (W : FullFlag n) :
    Bornology.IsVonNBounded ℝ {v : Tangent W | form W v v < 1} := by
  have H : Bornology.IsVonNBounded ℝ (Metric.closedBall (0 : Off n → ℝ) 1) :=
    (NormedSpace.isVonNBounded_iff ℝ).mpr Metric.isBounded_closedBall
  refine (H.image (components W).symm.toContinuousLinearMap).subset ?_
  intro v hv
  refine ⟨components W v,?_,(components W).symm_apply_apply v⟩
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h : form W v v < 1 := hv
  rw [form_apply,pairing_sum] at h
  have hh : ∑ p, components W v p * components W v p < 1 := h
  have hi := (Finset.single_le_sum (f := fun p => components W v p * components W v p)
    (fun p _ => mul_self_nonneg _) (Finset.mem_univ i)).trans hh.le
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith

end FlagAreas.Riemann
