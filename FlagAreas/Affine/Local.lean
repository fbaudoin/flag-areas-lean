module

public import FlagAreas.Affine.Lift
public import FlagAreas.Patching.Version

/-! Local recovery of invariant matrix tests by compact affine tests. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Construction
open scoped NNReal Matrix.Norms.Operator BigOperators ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Affine

open FlagAreas.Uniqueness

variable {n : ℕ} {r : Fin n} {F : Mat n → ℂ}
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t : ℝ} {A : Set Ω}

theorem cutoff (r : Fin n) (hF : ContDiff ℝ 2 F) (hi : invariant F) (z : AffineSpace n) :
    ∃ (δ : ℝ) (f : AffineSpace n → ℂ), 0 < δ ∧ ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
      ∀ V : Frame n, InChart V r → dist (ratios r V) z < δ → F V = f (ratios r V) := by
  let b : ContDiffBump z := ⟨1,2,by norm_num,by norm_num⟩
  let f (w : AffineSpace n) := (b w : ℂ) * F (restore r w)
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp b.eventuallyEq_one
  refine ⟨δ,f,hd,(Complex.ofRealCLM.contDiff.comp b.contDiff).mul
    (hF.comp (restore_smooth r)),?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z b.rOut)
    intro w hw
    rw [← b.tsupport_eq]
    exact subset_closure (show w ∈ Function.support b from fun he => hw (by simp [f,he]))
  intro V hv h
  simp [f,hδ h,hi.restore_eq V hv]

theorem local_operator {G : Mat n → ℂ} {z : AffineSpace n} {δ : ℝ}
    (h : ∀ V : Frame n, InChart V r → dist (ratios r V) z < δ → F V = G V)
    {V : Frame n} (hv : InChart V r) (hz : dist (ratios r V) z < δ) :
    matrixOperator direction F V = matrixOperator direction G V := by
  unfold matrixOperator
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : (fun s => F (flow V (direction i j) s)) =ᶠ[𝓝 0]
      (fun s => G (flow V (direction i j) s)) := by
    have hc := (flow_deriv V (direction i j) 0).continuousAt
    have hn : pivotProduct r (flow V (direction i j) 0) ≠ 0 := by
      rw [flow_zero,pivotProduct_ne]
      exact hv
    have ht := ((ratios_smooth r hn).continuousAt.comp hc).dist
      (continuousAt_const (y := z))
    have hb : dist ((ratios r ∘ flow V (direction i j)) 0) z < δ := by
      simpa only [Function.comp_apply,flow_zero] using hz
    filter_upwards [((pivotProduct_smooth r).continuous.continuousAt.comp hc).eventually_ne hn,
      ht.eventually (gt_mem_nhds hb)] with s hs h'
    exact h ⟨_,flow_unitary V (direction_skew i j) s⟩ ((pivotProduct_ne r _).mp hs) h'
  exact he.deriv.deriv.self_of_nhds

theorem affine_test (p : FlagDiffusion P ℱ r X) {f : AffineSpace n → ℂ}
    (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f)
    (he : ∀ V : Frame n, InChart V r → F V = f (ratios r V)) :
    LocalTest P ℱ (fun t x => F (lift r X t x))
      (fun t x => matrixOperator direction F (lift r X t x)) := by
  apply (p.test f hf hs).congr
  filter_upwards [lift_spec p] with x hx t ht
  have hv := (hx t ht).1
  have h : coordinates X r t x = ratios r (lift r X t x) := by
    rw [← projected_coordinates]
    exact congrArg (coord r) (hx t ht).2.1.symm
  rw [h,he _ hv,operator_on_chart r (G := fun M => f (ratios r M)) he direction_skew hv,
    unitary_affine_generator _ _ hv hf.contDiffAt]
  exact ⟨rfl,rfl⟩

open Patching

theorem chart (p : FlagDiffusion P ℱ r X) (hF : ContDiff ℝ 2 F) (hi : invariant F)
    (z : AffineSpace n) :
    ChartTest P ℱ (coordinates X r) (fun t x => F (lift r X t x))
      (fun t x => matrixOperator direction F (lift r X t x)) z := by
  obtain ⟨δ,f,hd,hf,hs,he⟩ := cutoff r hF hi z
  obtain ⟨G,hG,hg⟩ := affine_extension r hf hs
  have q := lift_cont p
  refine ⟨δ,_,_,hd,affine_test p hf hs hg,q.bounded direction hG,
    q.paths.mono fun _ h => (hG.continuous.comp continuous_subtypeVal).comp_continuousOn h,?_⟩
  have H (V : Frame n) (hv : InChart V r) (hz : dist (ratios r V) z < δ) :
      F V = G V := (he V hv hz).trans (hg V hv).symm
  filter_upwards [lift_spec p] with x hx t ht hz
  have hv := (hx t ht).1
  have h : coordinates X r t x = ratios r (lift r X t x) := by
    rw [← projected_coordinates]
    exact congrArg (coord r) (hx t ht).2.1.symm
  rw [h] at hz
  exact ⟨H _ hv hz,local_operator H hv hz⟩

def Problem (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (U : ℝ → Ω → Frame n) : Prop :=
  ∀ F : Mat n → ℂ, ContDiff ℝ 2 F → invariant F →
    LocalTest P ℱ (fun t x => F (U t x)) (fun t x => matrixOperator direction F (U t x))

theorem problem [IsProbabilityMeasure P] (p : FlagDiffusion P ℱ r X) :
    Problem P ℱ (lift r X) := by
  intro F hF hi
  have q := lift_cont p
  have hm : Observed ℱ (coordinates X r) := by
    intro t ht
    rw [Real.toNNReal_of_nonneg ht]
    exact p.adapted ⟨t,ht⟩
  have he {G : Mat n → ℂ} (hG : Continuous G) :
      Observed ℱ (fun t x => G (lift r X t x)) := by
    have hc : Continuous (fun z : Entries n => G (Matrix.of z)) :=
      hG.comp (continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i))
    exact fun _ ht => hc.measurable.comp (read_adapted q ht)
  refine chart_test (q.bounded direction hF) hm univ (fun z _ => chart p hF hi z)
    (p.paths.mono fun _ hw => ⟨hw,fun _ _ => trivial⟩) (he hF.continuous) ?_
  simp_rw [matrixOperator_eq direction hF]
  exact he (extendedOperator_continuous direction hF)


end FlagAreas.Affine
