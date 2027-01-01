module

public import FlagAreas.Geometry.AffineGenerator

/-! Compactly supported affine tests admit globally smooth matrix
extensions agreeing on all unitary frames in the chart. -/

open Filter Topology Set Matrix Complex
open scoped Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Geometry

variable {n : ℕ} (r : Fin n)

def pivotProduct (M : Mat n) : ℂ := ∏ j, M r j

theorem pivotProduct_smooth : ContDiff ℝ 2 (pivotProduct r) := by
  suffices H : ∀ s : Finset (Fin n), ContDiff ℝ 2 (fun M : Mat n => ∏ j ∈ s, M r j) from
    H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp; exact contDiff_const
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (Matrix.entryLinearMap ℝ ℂ r a).toContinuousLinearMap.contDiff.mul ih

theorem pivotProduct_ne (M : Mat n) : pivotProduct r M ≠ 0 ↔ ∀ j, M r j ≠ 0 := by
  simp [pivotProduct, Finset.prod_ne_zero_iff]

def radialProduct (z : AffineSpace n) :=
  ∏ j, (1 + ∑ i ∈ Finset.univ.erase r, ‖z (i,j)‖^2)

theorem radialProduct_eq (V : Frame n) (hv : InChart V r) :
    ‖pivotProduct r V‖^2 = 1 / radialProduct r (ratios r V) := by
  rw [pivotProduct, norm_prod, ← Finset.prod_pow]
  change ∏ j, weights V r j = _
  simp_rw [weight_radius V r hv, Finset.prod_div_distrib, Finset.prod_const_one]
  rfl

theorem support_separated {f : AffineSpace n → ℂ} (hf : HasCompactSupport f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V : Frame n, InChart V r → f (ratios r V) ≠ 0 →
      δ ≤ ‖pivotProduct r V‖ := by
  have hc : Continuous (radialProduct r) := by unfold radialProduct; fun_prop
  obtain ⟨C,hC⟩ := hf.isCompact.bddAbove_image hc.continuousOn
  refine ⟨Real.sqrt (1 / max C 1), by positivity, ?_⟩
  intro V hv hn
  rw [Real.sqrt_le_iff, radialProduct_eq r V hv]
  refine ⟨norm_nonneg _, one_div_le_one_div_of_le ?_ ?_⟩
  · unfold radialProduct
    exact Finset.prod_pos fun i _ => by positivity
  · exact (hC ⟨ratios r V, subset_closure (show ratios r V ∈ Function.support f from hn), rfl⟩).trans
      (le_max_left _ _)

theorem ratios_smooth {M : Mat n} (h : pivotProduct r M ≠ 0) :
    ContDiffAt ℝ 2 (ratios r) M := by
  apply contDiffAt_pi.mpr
  intro p
  have he (i j : Fin n) : ContDiffAt ℝ 2 (fun X : Mat n => X i j) M :=
    (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.contDiffAt
  simp only [ratios, div_eq_mul_inv]
  exact (he _ _).mul ((he _ _).inv ((pivotProduct_ne r M).mp h _))

theorem affine_extension_zero {f : AffineSpace n → ℂ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) :
    ∃ F : Mat n → ℂ, ContDiff ℝ 2 F ∧ (∀ V : Frame n, InChart V r → F V = f (ratios r V)) ∧
      ∀ V : Frame n, ¬ InChart V r → F V = 0 := by
  obtain ⟨δ,hd,hδ⟩ := support_separated r hs
  let b := Area.cutoff δ hd
  let F (M : Mat n) := Complex.ofReal (1 - b (pivotProduct r M)) * f (ratios r M)
  refine ⟨F, contDiff_iff_contDiffAt.mpr ?_, ?_, ?_⟩
  · intro M
    by_cases h : pivotProduct r M = 0
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      have H := (pivotProduct_smooth r).continuous.tendsto M
      rw [h] at H
      filter_upwards [H.eventually b.eventuallyEq_one] with X hx
      simp [F, hx]
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp M
        (contDiffAt_const.sub (b.contDiffAt.comp M (pivotProduct_smooth r).contDiffAt))).mul
        (hf.contDiffAt.comp M (ratios_smooth r h))
  · intro V hv
    by_cases h : f (ratios r V) = 0
    · simp [F,h]
    have hb : b (pivotProduct r V) = 0 := by
      by_contra hb
      change pivotProduct r V ∈ Function.support b at hb
      rw [b.support_eq, Metric.mem_ball, dist_zero_right] at hb
      exact (hδ V hv h).not_gt hb
    simp [F,hb]
  · intro V hv
    have H : pivotProduct r V = 0 := by
      by_contra hn
      exact hv ((pivotProduct_ne r V).mp hn)
    simp [F,H,b.eventuallyEq_one.self_of_nhds]

theorem affine_extension {f : AffineSpace n → ℂ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) :
    ∃ F : Mat n → ℂ, ContDiff ℝ 2 F ∧ ∀ V : Frame n, InChart V r → F V = f (ratios r V) := by
  obtain ⟨F,hF,he,_⟩ := affine_extension_zero r hf hs
  exact ⟨F,hF,he⟩

theorem operator_on_chart {F G : Mat n → ℂ} (h : ∀ V : Frame n, InChart V r → F V = G V)
    {D : Directions n} (hd : ∀ i j, Skew (D i j)) {V : Frame n} (hv : InChart V r) :
    matrixOperator D F V = matrixOperator D G V := by
  unfold matrixOperator
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : (fun s => F (flow V (D i j) s)) =ᶠ[𝓝 0] (fun s => G (flow V (D i j) s)) := by
    have hc := (pivotProduct_smooth r).continuous.continuousAt.comp
      (flow_deriv V (D i j) 0).continuousAt
    have hn : pivotProduct r (flow V (D i j) 0) ≠ 0 := by
      rw [flow_zero, pivotProduct_ne]
      exact hv
    filter_upwards [hc.eventually_ne hn] with s hs
    exact h ⟨_, flow_unitary V (hd i j) s⟩ ((pivotProduct_ne r _).mp hs)
  exact he.deriv.deriv.self_of_nhds

end FlagAreas.Geometry
