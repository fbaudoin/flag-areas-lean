module

public import FlagAreas.Metric.Problem
public import FlagAreas.Gaussian.Regular
public import FlagAreas.Berger.Law

/-! Reconstruction of complex martingale tests from the real weak problem. -/

open Filter Topology MeasureTheory Set Matrix Complex
open FlagAreas.Geometry hiding normalized
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Metric

open FlagAreas.Normal Berger Surface
variable {n : ℕ} {b : ℝ} {f g : Row n → ℂ}

variable {z v w : Row n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {Z : ℝ → Ω → Row n}

open Construction

theorem cast {F G : ℝ → Ω → ℝ} (p : LocalTest P ℱ F G) :
    LocalTest P ℱ (fun t ω => (F t ω : ℂ)) (fun t ω => (G t ω : ℂ)) := by
  obtain ⟨τ,hτ,M,hm,heq⟩ := p
  refine ⟨τ,hτ,fun k t ω => (M k t ω : ℂ),fun k => ?_,?_⟩
  · constructor
    · intro t
      exact Complex.continuous_ofReal.comp_stronglyMeasurable ((hm k).stronglyMeasurable t)
    · intro i j hij
      have hc := Complex.ofRealCLM.comp_condExp_comm (m := ℱ i) ((hm k).integrable j)
      simp only [Function.comp_def,Complex.ofRealCLM_apply] at hc
      exact hc.symm.trans (((hm k).condExp_ae_eq hij).mono fun ω he => congrArg Complex.ofReal he)
  filter_upwards [heq] with ω h k t
  simp [h,compensated,accumulated,intervalIntegral.integral_ofReal]

variable [IsProbabilityMeasure P]

theorem Problem.part (hn : 0 < n) (hb : b ≠ 0) (p : Problem b P ℱ Z)
    (hf : ContDiff ℝ 2 f) (L : ℂ →L[ℝ] ℝ) :
    ∃ M : ℝ → Ω → ℂ, Fair P ℱ M ∧ ∀ᵐ ω ∂P, ∀ t, 0 ≤ t →
      M t ω = ↑(L (compensated (fun r x => f (Z r x)) (fun r x => generator b f (Z r x)) t ω)) := by
  let F (z : Row n) := (L (f z) : ℂ)
  let G (z : Row n) := (L (generator b f z) : ℂ)
  have hc : ContDiff ℝ 2 (L ∘ f) := L.contDiff.comp hf
  have H := p.tests _ _ hc (show Weak b (L ∘ f) (laplacian b (L ∘ f)) from
    ⟨lap_cont b hc,fun _ h => weak hn hb h hc⟩)
  have h : LocalTest P ℱ (fun t ω => F (Z t ω)) (fun t ω => G (Z t ω)) := by
    apply (cast H).congr
    filter_upwards [p.paths] with ω hw t ht
    exact ⟨rfl,congrArg Complex.ofReal (component L b hn hf (hw.2 t ht))⟩
  have hF : Continuous F := Complex.continuous_ofReal.comp (L.continuous.comp hf.continuous)
  have hG : Continuous G := Complex.continuous_ofReal.comp (L.continuous.comp (generator_cont b hf))
  have hm (t : ℝ) (ht : 0 ≤ t) := (p.observed t ht).mono (ℱ.le _) le_rfl
  have hB : BoundedTest P (fun t ω => F (Z t ω)) (fun t ω => G (Z t ω)) := by
    obtain ⟨C,hC⟩ := sphere_compact.exists_bound_of_continuousOn hF.continuousOn
    obtain ⟨K,hK⟩ := sphere_compact.exists_bound_of_continuousOn hG.continuousOn
    exact ⟨fun _ hs => (hF.measurable.comp (hm _ hs)).aestronglyMeasurable,
      fun _ hs => (hG.measurable.comp (hm _ hs)).aestronglyMeasurable,
      p.paths.mono fun _ hw => hG.comp_continuousOn hw.1,
      max 0 (max C K),le_max_left _ _,p.paths.mono fun _ hw t ht =>
        ⟨(hC _ (hw.2 t ht)).trans ((le_max_left _ _).trans (le_max_right _ _)),
         (hK _ (hw.2 t ht)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  obtain ⟨M,hM,he⟩ := Gaussian.regular_of_local h hB
    (p.paths.mono fun _ hw => hF.comp_continuousOn hw.1)
  refine ⟨M,hM.fair,?_⟩
  filter_upwards [he,p.paths] with ω hw hp t ht
  have c : Continuous (fun s : ℝ => generator b f (Z (max s 0) ω)) :=
    (generator_cont b hf).comp (hp.1.comp_continuous (continuous_id.max continuous_const)
      (fun s => le_max_right s 0))
  have hi := L.intervalIntegral_comp_comm (c.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
  simp only [hw t ht,compensated,accumulated,F,G,intervalIntegral.integral_ofReal,
    map_sub,ofReal_sub,hi]


theorem Problem.diffusion (hn : 0 < n) (hb : b ≠ 0) (p : Problem b P ℱ Z) :
    Diffusion b P ℱ Z := by
  refine ⟨p.observed,p.paths,fun f hf => ?_⟩
  obtain ⟨M,hM,he⟩ := p.part hn hb hf Complex.reCLM
  obtain ⟨N,hN,hi⟩ := p.part hn hb hf Complex.imCLM
  let W (t : ℝ) (ω : Ω) := M t ω + N t ω * I
  have H : Fair P ℱ W := by
    refine ⟨fun t => (hM.meas t).add ((hN.meas t).mul stronglyMeasurable_const),
      fun t => (hM.int t).add ((hN.int t).mul_const _),?_⟩
    intro s t hst A ha
    unfold W
    rw [integral_add (hM.int s).restrict ((hN.int s).mul_const _).restrict,
      integral_add (hM.int t).restrict ((hN.int t).mul_const _).restrict,
      integral_mul_const,integral_mul_const,hM.eq s t hst A ha,hN.eq s t hst A ha]
  refine ⟨fun k _ => k,.of_forall fun _ => tendsto_natCast_atTop_atTop,
    fun k t => W (min (t:ℝ) (k:ℝ)),fun k => ?_,?_⟩
  · simpa only [NNReal.coe_natCast] using! (H.stop k).martingale
  filter_upwards [he,hi] with ω hr hj k t
  have ht := le_min t.val_nonneg (Nat.cast_nonneg (α := ℝ) k)
  unfold W
  erw [NNReal.coe_min,NNReal.coe_natCast,hr _ ht,hj _ ht]
  exact Complex.re_add_im _

theorem iff (hn : 0 < n) (hb : b ≠ 0) :
    Problem b P ℱ Z ↔ Diffusion b P ℱ Z :=
  ⟨Problem.diffusion hn hb,problem hn hb⟩

theorem Problem.law {Γ : Type*} [m' : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 m'} {W : ℝ → Γ → Row n} (hn : 0 < n) (hb : b ≠ 0)
    (p : Problem b P ℱ Z) (q : Problem b Q 𝒢 W)
    (init : P.map (Z 0) = Q.map (W 0)) :
    P.map (tracePath Z) = Q.map (tracePath W) :=
  (p.diffusion hn hb).law (q.diffusion hn hb) init

end FlagAreas.Metric
