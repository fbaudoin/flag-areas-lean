module

public import FlagAreas.Projective.Generator
public import FlagAreas.Affine.Local

/-! Compactly supported tests of one projective column need not have compact flag support. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Projective

variable {n : ℕ} {r : Fin n} {U : Frame n} {A D : Mat n}

open MeasureTheory

variable {j : Fin n} {f : Row n → ℂ}

theorem separated (r j : Fin n) (hs : HasCompactSupport f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V : Frame n, V r j ≠ 0 → f (affine r j V) ≠ 0 →
      δ ≤ ‖V r j‖ := by
  let g (z : Row n) := ∑ i, ‖z i‖^2
  have hc : Continuous g := by unfold g; fun_prop
  obtain ⟨C,hC⟩ := hs.isCompact.bddAbove_image hc.continuousOn
  refine ⟨Real.sqrt (1 / max C 1),by positivity,?_⟩
  intro V hv hn
  have H : g (affine r j V) ≤ max C 1 :=
    (hC ⟨_,subset_closure (show affine r j V ∈ Function.support f from hn),rfl⟩).trans
      (le_max_left _ _)
  simp only [g,affine,norm_div,div_pow,← Finset.sum_div,column_norm] at H
  rw [Real.sqrt_le_iff]
  have hp := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)
  exact ⟨norm_nonneg _,by simpa using one_div_le_one_div_of_le (by positivity) H⟩

theorem extension (r j : Fin n) (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    ∃ F : Mat n → ℂ, ContDiff ℝ 2 F ∧ Affine.invariant F ∧
      ∀ V : Frame n, InChart V r → F V = f (affine r j V) := by
  obtain ⟨δ,hd,hδ⟩ := separated r j hs
  let b := Area.cutoff δ hd
  let F (M : Mat n) := Complex.ofReal (1 - b (M r j)) * f (affine r j M)
  have he (V : Frame n) (h : V r j ≠ 0) : F V = f (affine r j V) := by
    by_cases hz : f (affine r j V) = 0
    · simp [F,hz]
    have hb : b (V r j) = 0 := by
      by_contra hb
      change V r j ∈ Function.support b at hb
      rw [b.support_eq,Metric.mem_ball,dist_zero_right] at hb
      exact (hδ V h hz).not_gt hb
    simp [F,hb]
  refine ⟨F,contDiff_iff_contDiffAt.mpr ?_,?_,fun V hv => he V (hv j)⟩
  · intro M
    have H (i) : ContDiff ℝ 2 (fun X : Mat n => X i j) :=
      (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff
    by_cases h : M r j = 0
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      have K := (H r).continuous.tendsto M
      rw [h] at K
      filter_upwards [K.eventually b.eventuallyEq_one] with X hx
      simp [F,hx]
    have hs' : ContDiffAt ℝ 2 (affine r j) M := by
      apply contDiffAt_pi.mpr
      intro i
      simp only [affine,div_eq_mul_inv]
      exact (H i).contDiffAt.mul ((H r).contDiffAt.inv h)
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp M
      (contDiffAt_const.sub (b.contDiffAt.comp M (H r).contDiffAt))).mul
      (hf.contDiffAt.comp M hs')
  intro V W hw
  obtain ⟨d,h₁,h₂⟩ := (flag_eq_iff _ _).mp hw
  have hn : d j ≠ 0 := norm_ne_zero_iff.mp (by rw [h₁];norm_num)
  by_cases hv : V r j = 0
  · simp [F,h₂,hv,b.eventuallyEq_one.self_of_nhds]
  rw [he V hv,he W (by rw [h₂]; exact mul_ne_zero hv hn)]
  congr 1
  funext i
  simp only [affine,h₂,mul_div_mul_right _ _ hn]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → FullFlag n}

def col (X : ℝ → Ω → FullFlag n) (r j : Fin n) (t : ℝ) (x : Ω) : Row n :=
  fun i => (X t x).chart r i j

structure Diffusion (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (r : Fin n)
    (Z : ℝ → Ω → Row n) : Prop where
  pivot : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → Z t x r = 1
  adapted : ∀ t : ℝ≥0, Measurable[ℱ t] (Z t)
  paths : ∀ᵐ x ∂P, ContinuousOn (fun t => Z t x) (Ici 0)
  test : ∀ g : Row n → ℂ, ContDiff ℝ 2 g → HasCompactSupport g →
    LocalTest P ℱ (fun t x => g (Z t x)) (fun t x => generator r g (Z t x))

theorem column [IsProbabilityMeasure P] (p : FlagDiffusion P ℱ r X) (j : Fin n) :
    Diffusion P ℱ r (col X r j) := by
  have E := Affine.lift_spec p
  constructor
  · filter_upwards [E] with x hx t ht
    unfold col
    rw [← (hx t ht).2.1,projection,flag_chart]
    exact pivot _ _ (hx t ht).1 j
  · intro t
    have H := p.adapted t
    let _ := ℱ t
    exact Measurable.of_eval fun i => (measurable_pi_apply (i,j)).comp H
  · filter_upwards [p.paths] with x hx
    exact (show Continuous (fun z : AffineSpace n => fun i => z (i,j)) by fun_prop).comp_continuousOn hx
  intro g hg hs
  obtain ⟨F,hF,hi,he⟩ := extension r j hg hs
  apply (Affine.problem p F hF hi).congr
  filter_upwards [E] with x hx t ht
  have H : col X r j t x = affine r j (Affine.lift r X t x) := by
    unfold col
    rw [← (hx t ht).2.1,projection,flag_chart]
    rfl
  rw [H,he _ (hx t ht).1,operator_on_chart r (G := fun M => g (affine r j M)) he
    direction_skew (hx t ht).1,restrict_column (hx t ht).1 j hg.contDiffAt]
  exact ⟨rfl,rfl⟩

end FlagAreas.Projective
