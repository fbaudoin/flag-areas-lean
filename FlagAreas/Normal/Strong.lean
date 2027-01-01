module

public import FlagAreas.Normal.Grid

/-! The strong Markov identity at arbitrary finite stopping times. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

variable {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} {𝒢 : Filtration ℝ≥0 k}
    {V' : ℝ → Γ → Frame n} {s t u : ℝ} {A : Set Ω} {g : FullFlag n → ℂ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

variable {τ : Ω → ℝ≥0}

theorem Diffusion.strong_markov (p : Diffusion P ℱ X) (q : ContinuousFrame Q 𝒢 V')
    (hq : MatrixProblem direction Q 𝒢 V') (h0 : ∀ᵐ y ∂Q, V' 0 y = 1)
    (hτ : Known ℱ τ univ) (ha : Known ℱ τ A) (ht : 0 ≤ t) (hg : Continuous g) :
    (∫ x in A, g (X (τ x+t) x) ∂P) = ∫ x in A, heat Q V' t g (X (τ x) x) ∂P := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hc := feller q ht hg
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have H := grid_limit hτ ha (P := P) (f := fun s x => g (X (s+t) x))
    (fun s hs => hg.measurable.comp (p.observed (add_nonneg hs ht)))
    (fun _ _ _ => hC _ trivial)
    (p.paths.mono fun _ hx => hg.comp_continuousOn
      (hx.comp (f := fun s => s+t) (by fun_prop) fun _ hs => add_nonneg hs ht))
  have K := grid_limit hτ ha (P := P) (f := fun s x => heat Q V' t g (X s x))
    (fun s hs => hc.measurable.comp (p.observed hs))
    (fun _ _ _ => hD _ trivial) (p.paths.mono fun _ hx => hc.comp_continuousOn hx)
  apply tendsto_nhds_unique H
  refine K.congr (fun k => tsum_congr fun j => ?_)
  exact (p.markov q hq h0 (tick_nonneg k j) (ha.slice k j) ht hg).symm

omit [IsProbabilityMeasure P] in
theorem Diffusion.stopped_meas (p : Diffusion P ℱ X) (hτ : Known ℱ τ univ) (ht : 0 ≤ t) :
    AEMeasurable (fun x => X (τ x+t) x) P := by
  apply (projectors_embedding n).aemeasurable_comp_iff.mp
  apply aemeasurable_of_tendsto_metrizable_ae' (f := fun k x => projectors (X (rounded τ k x+t) x))
    (fun k => ((projectors_embedding n).measurable.comp
      (rounded_meas hτ (f := fun s => X (s+t))
        (fun _ hs => p.observed (add_nonneg hs ht)) k)).aemeasurable)
  filter_upwards [p.paths] with x hx
  apply (embedding n).continuous.continuousAt.tendsto.comp
  apply (hx (τ x+t) (add_nonneg (τ x).val_nonneg ht)).tendsto.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨(tick_limit (τ x)).add_const t,
    .of_forall fun _ => add_nonneg (tick_nonneg _ _) ht⟩

theorem evolve_test (q : ContinuousFrame Q 𝒢 V') (ht : 0 ≤ t) (hg : Continuous g)
    (μ : Measure (FullFlag n)) [IsFiniteMeasure μ] :
    (∫ W, g W ∂evolve μ (Q.map (V' t))) = ∫ W, heat Q V' t g W ∂μ := by
  have hm := observed q ht
  have : IsProbabilityMeasure (Q.map (V' t)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hi : Integrable (fun z : FullFlag n × Frame n => g (act z.2 z.1))
      (μ.prod (Q.map (V' t))) := by
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    exact (integrable_const C).mono' (hg.measurable.comp (action_meas n)).aestronglyMeasurable
      (.of_forall fun _ => hC _ trivial)
  rw [evolve,integral_map (action_meas n).aemeasurable hg.aestronglyMeasurable,
    integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with W
  have hc := (hg.comp (joint n)).comp (continuous_id.prodMk (continuous_const (y := W)))
  exact integral_map hm.aemeasurable hc.aestronglyMeasurable

theorem Diffusion.strong_transition (p : Diffusion P ℱ X) (q : ContinuousFrame Q 𝒢 V')
    (hq : MatrixProblem direction Q 𝒢 V') (h0 : ∀ᵐ y ∂Q, V' 0 y = 1)
    (hτ : Known ℱ τ univ) (ha : Known ℱ τ A) (ht : 0 ≤ t) :
    (P.restrict A).map (fun x => X (τ x+t) x) =
      evolve ((P.restrict A).map (fun x => X (τ x) x)) (Q.map (V' t)) := by
  have hm : AEMeasurable (fun x => X (τ x) x) P := by
    simpa only [add_zero] using p.stopped_meas hτ (t := 0) le_rfl
  unfold evolve
  apply Normal.ext
  intro g h
  have hg := smooth_cont h
  rw [integral_map (p.stopped_meas hτ ht).restrict hg.aestronglyMeasurable,
    p.strong_markov q hq h0 hτ ha ht hg,← integral_map hm.restrict
      (feller q ht hg).aestronglyMeasurable]
  exact (evolve_test q ht hg _).symm

end FlagAreas.Normal
