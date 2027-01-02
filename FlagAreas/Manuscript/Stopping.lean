module

public import FlagAreas.Manuscript.Step
public import FlagAreas.Strong.Grid

/-! A stopped value measurable in the original filtration, even when
continuity holds only almost surely. Approximate the time from the left. -/

open Filter Topology MeasureTheory Set FlagAreas.Normal
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Manuscript

variable {Ω E : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {τ : Ω → ℝ≥0} {B : Set Ω}

abbrev atStop (h : Known ℱ τ univ) : MeasurableSpace Ω where
  MeasurableSet' S := Known ℱ τ S
  measurableSet_empty := fun _ => by simp
  measurableSet_compl := by
    intro S hs t
    rw [show Sᶜ ∩ {ω | τ ω ≤ t} = (univ ∩ {ω | τ ω ≤ t}) \ (S ∩ {ω | τ ω ≤ t}) by
      ext; simp; tauto]
    exact (h t).diff (hs t)
  measurableSet_iUnion := by
    intro f hf t
    rw [iUnion_inter]
    exact MeasurableSet.iUnion fun i => hf i t

theorem atStop_le (h : Known ℱ τ univ) : atStop h ≤ m := by
  intro S hs
  have he : S = ⋃ j : ℕ, S ∩ {ω | τ ω ≤ j} := by
    ext x
    simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq,exists_and_left]
    exact ⟨fun hx => ⟨hx,exists_nat_ge _⟩,fun hx => hx.1⟩
  rw [he]
  exact MeasurableSet.iUnion fun j => ℱ.le j _ (hs j)

def prior (k j : ℕ) := (tick k j - 1 / ((k:ℝ)+1)).toNNReal

theorem prior_le (k : ℕ) (u : ℝ≥0) : prior k (slot k u) ≤ u := by
  rw [prior,Real.toNNReal_le_iff_le_coe,tick,slot,← sub_div,
    div_le_iff₀ (by positivity : 0 < (k:ℝ)+1)]
  linarith [Nat.ceil_lt_add_one (show 0 ≤ (u:ℝ) * ((k:ℝ)+1) by positivity)]

theorem prior_limit (u : ℝ≥0) :
    Tendsto (fun k => (prior k (slot k u) : ℝ)) atTop (𝓝[Ici 0] (u:ℝ)) := by
  have H := (tick_limit u).sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at H
  have G := (continuous_real_toNNReal.tendsto _).comp H
  rw [Real.toNNReal_coe] at G
  exact tendsto_nhdsWithin_iff.mpr ⟨(NNReal.continuous_coe.tendsto u).comp G,
    .of_forall fun _ => NNReal.coe_nonneg _⟩

theorem known_slot (h : Known ℱ τ univ) (k j : ℕ) :
    MeasurableSet[atStop h] {ω | slot k (τ ω) = j} := by
  have H (i : ℕ) : MeasurableSet[atStop h] {ω | slot k (τ ω) ≤ i} := by
    intro s
    simp_rw [slot_le]
    have e : {ω | τ ω ≤ (tick k i).toNNReal} ∩ {ω | τ ω ≤ s} =
        univ ∩ {ω | τ ω ≤ min (tick k i).toNNReal s} := by ext; simp
    rw [e]
    exact ℱ.mono (min_le_right _ _) _ (h _)
  cases j with
  | zero => simpa using H 0
  | succ j =>
    convert (H (j+1)).diff (H j) using 1
    ext ω
    simp only [mem_ofPred_eq,Set.mem_sdiff]
    omega

variable [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [TopologicalSpace.IsCompletelyMetrizableSpace E] [Nonempty E]
    {Z : ℝ → Ω → E}

theorem stopped_version (h : Known ℱ τ univ)
    (hm : ∀ s : ℝ≥0, Measurable[ℱ s] (Z s))
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun s => Z s ω) (Ici 0)) :
    ∃ V : Ω → E, Measurable[atStop h] V ∧ ∀ᵐ ω ∂P, V ω = Z (τ ω) ω := by
  let f := fun k ω => Z (prior k (slot k (τ ω))) ω
  have hv (k : ℕ) : Measurable[atStop h] (f k) := by
    intro D hd
    have e : f k ⁻¹' D = ⋃ j, {ω | slot k (τ ω) = j} ∩ Z (prior k j) ⁻¹' D := by
      ext; simp [f]
    rw [e]
    apply MeasurableSet.iUnion
    intro j s
    rw [inter_right_comm]
    by_cases hj : prior k j ≤ s
    · exact (known_slot h k j s).inter (ℱ.mono hj _ (hm _ hd))
    have z : {ω | slot k (τ ω) = j} ∩ {ω | τ ω ≤ s} = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro x ⟨hx,hy⟩
      exact hj ((show prior k j ≤ τ x from (show slot k (τ x) = j from hx) ▸ prior_le k (τ x)).trans hy)
    simp [z]
  refine ⟨fun ω => limUnder atTop (fun k => f k ω),
    by let _ := atStop h; exact (StronglyMeasurable.limUnder (l := atTop) fun k => (hv k).stronglyMeasurable).measurable,?_⟩
  filter_upwards [hc] with ω hw
  exact ((hw _ (τ ω).coe_nonneg).tendsto.comp (prior_limit (τ ω))).limUnder_eq

open ProbabilityTheory

variable [IsProbabilityMeasure P]

theorem stopped_product (h : Known ℱ τ univ) (hb : Known ℱ τ B)
    (hm : ∀ s : ℝ≥0, Measurable[ℱ s] (Z s))
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun s => Z s ω) (Ici 0))
    {G : Type*} [MeasurableSpace G] {f : E → G} (hf : Measurable f)
    {F : Type*} [MeasurableSpace F] {Y : Ω → F} {ν : Measure F} [IsProbabilityMeasure ν]
    (hy : AEMeasurable Y P)
    (he : ∀ D, Known ℱ τ D → (P.restrict D).map Y = P D • ν) :
    (P.restrict B).map (fun ω => (f (Z (τ ω) ω),Y ω)) =
      ((P.restrict B).map (fun ω => f (Z (τ ω) ω))).compProd (Kernel.const G ν) := by
  obtain ⟨V,hv,ev⟩ := stopped_version h hm hc
  have g : Step P (atStop h) (f ∘ V) (hy.mk Y) (Kernel.const G ν) := by
    intro D hd C hC
    have H := (Measure.map_congr (ae_restrict_of_ae hy.ae_eq_mk.symm : hy.mk Y =ᵐ[P.restrict D] Y)).trans
      (he D hd)
    have E' := congrArg (fun μ : Measure F => μ C) H
    rw [Measure.map_apply hy.measurable_mk hC,Measure.restrict_apply (hy.measurable_mk hC),
      inter_comm,smul_apply,smul_eq_mul] at E'
    simpa [Kernel.const_apply,mul_comm] using E'
  have e : (fun ω => (f (Z (τ ω) ω),Y ω)) =ᵐ[P.restrict B] fun ω => (f (V ω),hy.mk Y ω) :=
    ae_restrict_of_ae ((ev.and hy.ae_eq_mk).mono fun _ eq => Prod.ext (congrArg f eq.1.symm) eq.2)
  rw [Measure.map_congr e,Measure.map_congr
    (ae_restrict_of_ae (ev.mono fun _ eq => congrArg f eq.symm) : (fun ω => f (Z (τ ω) ω)) =ᵐ[P.restrict B] f ∘ V)]
  exact g.joint (atStop_le h) (hf.comp hv) hy.measurable_mk hb

end FlagAreas.Manuscript
