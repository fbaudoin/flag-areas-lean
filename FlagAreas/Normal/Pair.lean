module

public import FlagAreas.Normal.Global
public import FlagAreas.SkewProduct.Average

/-! Pairing an arbitrary flag solution with independent unitary motion. -/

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

scoped instance frameCountable (n : ℕ) : SecondCountableTopology (Frame n) := by
  have hc : CompactSpace (Frame n) := inferInstance
  have H (E : Type) [MetricSpace E] [CompactSpace E] : SecondCountableTopology E := inferInstance
  exact @H (Frame n) inferInstance hc

theorem joint (n : ℕ) : Continuous (Function.uncurry (act (n := n))) := by
  let f (z : Frame n × Frame n) := (z.1,flag z.2)
  have hc : Continuous f := continuous_fst.prodMk ((flag_continuous n).comp continuous_snd)
  have hs : Function.Surjective f := fun z => ⟨(z.1,rep z.2),Prod.ext rfl (flag_rep _)⟩
  apply (Topology.IsQuotientMap.of_surjective_continuous hs hc).continuous_iff.mpr
  simp only [Function.comp_def,Function.uncurry,f,act_flag]
  exact (flag_continuous n).comp (continuous_fst.mul continuous_snd)

omit [IsProbabilityMeasure Q] in
theorem observed (q : ContinuousFrame Q 𝒢 V') (ht : 0 ≤ t) : Measurable (V' t) :=
  (entry_embedding n).measurable_comp_iff.mp (Uniqueness.read_meas q ht)

omit [IsProbabilityMeasure P] in
theorem Diffusion.observed (p : Diffusion P ℱ X) (ht : 0 ≤ t) : Measurable (X t) :=
  (p.adapted ⟨t,ht⟩).mono (ℱ.le _) le_rfl

def pair (X : ℝ → Ω → FullFlag n) (V' : ℝ → Γ → Frame n) (s t : ℝ) (z : Ω × Γ) :=
  act (V' t z.2) (X s z.1)

theorem pair_int (p : Diffusion P ℱ X) (q : ContinuousFrame Q 𝒢 V')
    (hg : Continuous g) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Integrable (fun z => g (pair X V' s t z)) (P.prod Q) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hm := (hg.comp (joint n)).measurable.comp
    (((observed q ht).comp (measurable_snd (α := Ω))).prodMk ((p.observed hs).comp measurable_fst))
  exact (integrable_const C).mono' hm.aestronglyMeasurable (.of_forall fun _ => hC _ trivial)

def average (P : Measure Ω) (Q : Measure Γ) (A : Set Ω) (X : ℝ → Ω → FullFlag n)
    (V' : ℝ → Γ → Frame n) (g : FullFlag n → ℂ) (s t : ℝ) :=
  ∫ z in Prod.fst ⁻¹' A, g (pair X V' s t z) ∂P.prod Q

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem pair_paths (p : Diffusion P ℱ X) (q : ContinuousFrame Q 𝒢 V') :
    ∀ᵐ z ∂P.prod Q, ContinuousOn (fun a : ℝ × ℝ => pair X V' a.1 a.2 z)
      (Ici 0 ×ˢ Ici 0) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae p.paths,
    Measure.quasiMeasurePreserving_snd.ae q.paths] with z hx hy
  have h₁ : ContinuousOn (fun a : ℝ × ℝ => V' a.2 z.2) (Ici 0 ×ˢ Ici 0) :=
    hy.comp (f := Prod.snd) continuous_snd.continuousOn fun _ h => h.2
  have h₂ : ContinuousOn (fun a : ℝ × ℝ => X a.1 z.1) (Ici 0 ×ˢ Ici 0) :=
    hx.comp (f := Prod.fst) continuous_fst.continuousOn fun _ h => h.1
  have hc := (joint n).comp_continuousOn (h₁.prodMk h₂)
  exact hc

theorem average_cont (p : Diffusion P ℱ X) (q : ContinuousFrame Q 𝒢 V')
    (hg : Continuous g) (A : Set Ω) :
    ContinuousOn (fun a : ℝ × ℝ => ∫ z in Prod.fst ⁻¹' A, g (pair X V' a.1 a.2 z) ∂P.prod Q) (Ici 0 ×ˢ Ici 0) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact continuousOn_of_dominated (bound := fun _ => C)
    (F := fun a : ℝ × ℝ => fun z => g (pair X V' a.1 a.2 z))
    (fun _ ha => (pair_int p q hg ha.1 ha.2).restrict.aestronglyMeasurable)
    (fun _ _ => Eventually.of_forall fun _ => hC _ trivial) (integrable_const _) (ae_restrict_of_ae ((pair_paths p q).mono fun _ hz => hg.comp_continuousOn hz))

end FlagAreas.Normal
