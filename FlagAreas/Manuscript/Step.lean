module

public import FlagAreas.Manuscript.Past

/-! Composition of conditional laws on observed events. -/

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Manuscript

variable {Ω E F G : Type*} {a b : MeasurableSpace Ω} [m : MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace F] [MeasurableSpace G] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Set Ω}

/-- A transition identity tested on every event known at the observation time. -/
def Step (P : Measure Ω) (a : MeasurableSpace Ω) (Z : Ω → E) (Y : Ω → F)
    (K : Kernel E F) :=
  ∀ B, MeasurableSet[a] B → ∀ D, MeasurableSet D →
    P (B ∩ Y ⁻¹' D) = ∫⁻ ω in B, K (Z ω) D ∂P

theorem Step.joint {Z : Ω → E} {Y : Ω → F} {K : Kernel E F} [IsMarkovKernel K]
    (h : Step P a Z Y K) (ha : a ≤ m) (hz : Measurable[a] Z) (hy : Measurable Y)
    (hb : MeasurableSet[a] B) :
    (P.restrict B).map (fun ω => (Z ω,Y ω)) = ((P.restrict B).map Z).compProd K := by
  have hm := hz.mono ha le_rfl
  apply Measure.ext_prod
  intro C D hc hd
  rw [Measure.map_apply (hm.prodMk hy) (hc.prod hd),
    Measure.restrict_apply ((hm.prodMk hy) (hc.prod hd)),
    Measure.compProd_apply_prod hc hd,setLIntegral_map hc (K.measurable_coe hd) hm,
    Measure.restrict_restrict (hm hc),← h _ ((hz hc).inter hb) _ hd]
  congr 1
  ext ω
  simp only [mem_preimage,mem_prod,mem_inter_iff]
  tauto

omit [IsProbabilityMeasure P] in
theorem Step.comap {Z : Ω → E} {Y : Ω → F} {K : Kernel E F} (h : Step P a Z Y K)
    {g : G → E} (hg : Measurable g) {W : Ω → G} (e : g ∘ W = Z) :
    Step P a W Y (K.comap g hg) := by
  subst Z
  exact h

theorem step_of_condDistrib [StandardBorelSpace F] [Nonempty F]
    (ha : a ≤ m) {Y : Ω → F} (hy : Measurable Y) {K : Kernel E F} {Z : Ω → E}
    (h : ∀ᵐ ω ∂P, @condDistrib Ω Ω F _ _ _ m a Y id P _ ω = K (Z ω)) :
    Step P a Z Y K := by
  intro B hb D hd
  have hm : @Measurable Ω Ω m a id := fun _ h => ha _ h
  have hb' : MeasurableSet[MeasurableSpace.comap id a] B := by rw [MeasurableSpace.comap_id];exact hb
  rw [← setLIntegral_condDistrib_of_measurableSet hm hy.aemeasurable hd hb']
  exact lintegral_congr_ae (ae_restrict_of_ae (h.mono fun _ eq => congrArg (fun μ => μ D) eq))

/-- Keep the starting value to perform a measurable update after sampling. -/
def update (K : Kernel E F) [IsMarkovKernel K] (f : E × F → G) (hf : Measurable f) :
    Kernel E G where
  toFun z := ((K z).map (Prod.mk z)).map f
  measurable' := (Measure.measurable_map _ hf).comp Kernel.measurable_map_prodMk_left

instance update_markov (K : Kernel E F) [IsMarkovKernel K] (f : E × F → G) (hf : Measurable f) :
    IsMarkovKernel (update K f hf) where
  isProbabilityMeasure z := by
    change IsProbabilityMeasure (((K z).map (Prod.mk z)).map f)
    apply (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr
    exact (Measure.isProbabilityMeasure_map_iff (measurable_const.prodMk measurable_id).aemeasurable).mpr
      inferInstance

theorem map_compProd (μ : Measure E) [IsFiniteMeasure μ] (K : Kernel E F)
    [IsMarkovKernel K] (f : E × F → G) (hf : Measurable f) :
    (μ.compProd K).map f = μ.bind (update K f hf) := by
  rw [Measure.compProd_eq_bind_prodMk,
    Measure.map_bind Kernel.measurable_map_prodMk_left.aemeasurable hf.aemeasurable]
  rfl

theorem Step.compose {Z : Ω → E} {Y : Ω → F} {W : Ω → G}
    {K : Kernel E F} {L : Kernel (E × F) G} [IsMarkovKernel K] [IsMarkovKernel L]
    (h : Step P a Z Y K) (g : Step P b (fun ω => (Z ω,Y ω)) W L)
    (hab : a ≤ b) (hb : b ≤ m) (hz : Measurable[a] Z) (hy : Measurable[b] Y)
    (hw : @Measurable Ω G m _ W) (hB : MeasurableSet[a] B) :
    (P.restrict B).map (fun ω => (Z ω,Y ω,W ω)) =
      ((P.restrict B).map Z).compProd (K.compProd L) := by
  have H := h.joint (hab.trans hb) hz (hy.mono hb le_rfl) hB
  have G' := g.joint hb ((hz.mono hab le_rfl).prodMk hy) hw (hab _ hB)
  rw [← Measure.compProd_assoc',← H,← G',Measure.map_map
    MeasurableEquiv.prodAssoc.measurable
    (((hz.mono (hab.trans hb) le_rfl).prodMk (hy.mono hb le_rfl)).prodMk hw)]
  rfl

end FlagAreas.Manuscript
