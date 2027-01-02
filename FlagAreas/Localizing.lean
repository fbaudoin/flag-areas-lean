module

public import FlagAreas.Patching.Glue
public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! LocalTest and localizing sequences of stopping times.

The times in LocalTest are arbitrary random times. For a compensated process
with continuous paths they can be replaced by stopping times of the
right-continuous filtration, and the stopped process is the same martingale. -/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas

variable {Ω E : Type*} [m : MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {P : Measure Ω} {ℱ : Filtration ℝ≥0 m} {F G : ℝ → Ω → E}

/-- The infimum of the times in a countable dense set where two processes differ. -/
def firstDiff (M N : ℝ≥0 → Ω → E) (ω : Ω) : WithTop ℝ≥0 :=
  ⨅ i : {i : ℕ // M (TopologicalSpace.denseSeq ℝ≥0 i) ω ≠ N (TopologicalSpace.denseSeq ℝ≥0 i) ω},
    (TopologicalSpace.denseSeq ℝ≥0 i : WithTop ℝ≥0)

omit m [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
theorem firstDiff_lt {M N : ℝ≥0 → Ω → E} {ω : Ω} {a : WithTop ℝ≥0} :
    firstDiff M N ω < a ↔ ∃ i, M (TopologicalSpace.denseSeq ℝ≥0 i) ω ≠
      N (TopologicalSpace.denseSeq ℝ≥0 i) ω ∧
      (TopologicalSpace.denseSeq ℝ≥0 i : WithTop ℝ≥0) < a := by
  unfold firstDiff
  rw [iInf_lt_iff]
  constructor
  · rintro ⟨⟨i,hi⟩,h⟩
    exact ⟨i,hi,h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨⟨i,hi⟩,h⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem firstDiff_stopping {M N : ℝ≥0 → Ω → E}
    (hM : ∀ t, StronglyMeasurable[ℱ t] (M t)) (hN : ∀ t, StronglyMeasurable[ℱ t] (N t)) :
    IsStoppingTime ℱ.rightCont (firstDiff M N) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  apply ℱ.le_rightCont t
  have e : {ω | firstDiff M N ω < (t : WithTop ℝ≥0)} =
      ⋃ i ∈ {i : ℕ | TopologicalSpace.denseSeq ℝ≥0 i < t},
        {ω | M (TopologicalSpace.denseSeq ℝ≥0 i) ω = N (TopologicalSpace.denseSeq ℝ≥0 i) ω}ᶜ := by
    ext ω
    rw [mem_ofPred_eq,firstDiff_lt]
    simp only [mem_iUnion,mem_ofPred_eq,mem_compl_iff,WithTop.coe_lt_coe,exists_prop]
    exact ⟨fun ⟨i,h,k⟩ => ⟨i,k,h⟩,fun ⟨i,k,h⟩ => ⟨i,h,k⟩⟩
  rw [e]
  refine MeasurableSet.biUnion (to_countable _) fun i hi => ?_
  have hle : TopologicalSpace.denseSeq ℝ≥0 i ≤ t := le_of_lt hi
  exact (StronglyMeasurable.measurableSet_eq_fun ((hM _).mono (ℱ.mono hle))
    ((hN _).mono (ℱ.mono hle))).compl

omit m [NormedSpace ℝ E] [CompleteSpace E] in
/-- A path agrees with a continuous comparison path before the first difference. -/
theorem before_firstDiff {M N : ℝ≥0 → Ω → E} {ω : Ω}
    (hM : Continuous (fun t => M t ω)) (hN : Continuous (fun t => N t ω))
    {s : ℝ≥0} (hs : (s : WithTop ℝ≥0) < firstDiff M N ω) : M s ω = N s ω := by
  by_contra hne
  obtain ⟨b,hb,hsb⟩ : ∃ b : ℝ≥0, (b : WithTop ℝ≥0) ≤ firstDiff M N ω ∧ s < b := by
    rcases h : firstDiff M N ω with _ | b
    · exact ⟨s+1,le_top,lt_add_one s⟩
    · refine ⟨b,le_rfl,?_⟩
      rw [h] at hs
      exact WithTop.coe_lt_coe.mp hs
  have ho : IsOpen ({t | M t ω ≠ N t ω} ∩ Iio b) := (isOpen_ne_fun hM hN).inter isOpen_Iio
  obtain ⟨t,ht,i,rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _ ho
    ⟨s,hne,hsb⟩
  have : firstDiff M N ω < (b : WithTop ℝ≥0) :=
    firstDiff_lt.mpr ⟨i,ht.1,WithTop.coe_lt_coe.mpr ht.2⟩
  exact absurd (this.trans_le hb) (lt_irrefl _)

/-- The compensated process of F with drift G is a local martingale.

N is an adapted version of the compensated process, continuous outside a null
set. The stopping times σ k tend to infinity almost surely, and the process
stopped at σ k agrees at all times with a martingale of the original
filtration. By localizing_mono the times can be made nondecreasing. -/
def LocalMartingale (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (F G : ℝ → Ω → E) : Prop :=
  ∃ (N : ℝ≥0 → Ω → E) (σ : ℕ → Ω → WithTop ℝ≥0) (M : ℕ → ℝ≥0 → Ω → E),
    (∀ t, StronglyMeasurable[ℱ t] (N t)) ∧
    (∀ᵐ ω ∂P, Continuous (fun t => N t ω) ∧ ∀ t : ℝ≥0, N t ω = compensated F G t ω) ∧
    IsPreLocalizingSequence ℱ.rightCont σ P ∧
    (∀ k, Martingale (M k) ℱ P) ∧
    ∀ᵐ ω ∂P, ∀ k t, stoppedProcess N (σ k) t ω = M k t ω

/-- Every LocalTest with continuous compensated paths is a local martingale. -/
theorem LocalTest.localizing (h : LocalTest P ℱ F G)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t => compensated F G t ω) (Ici 0)) :
    LocalMartingale P ℱ F G := by
  obtain ⟨τ,hτ,M,hM,e⟩ := h
  let N (t : ℝ≥0) (ω : Ω) : E := limUnder atTop (fun k => M k t ω)
  have hN (t : ℝ≥0) : StronglyMeasurable[ℱ t] (N t) := by
    have h (k : ℕ) := (hM k).stronglyMeasurable t
    let _ := ℱ t
    exact StronglyMeasurable.limUnder h
  have eN : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, N t ω = compensated F G t ω := by
    filter_upwards [hτ,e] with ω hω he t
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [hω.eventually (eventually_ge_atTop t)] with k hk
    rw [he k t,min_eq_left hk]
  have cN : ∀ᵐ ω ∂P, Continuous (fun t => N t ω) := by
    filter_upwards [eN,hc] with ω he hω
    have H : Continuous (fun t : ℝ≥0 => compensated F G t ω) :=
      hω.comp_continuous NNReal.continuous_coe (fun t => t.coe_nonneg)
    exact H.congr fun t => (he t).symm
  have eM : ∀ᵐ ω ∂P, ∀ k t, M k t ω = N (min t (τ k ω)) ω := by
    filter_upwards [e,eN] with ω he hn k t
    rw [he k t,hn]
  have cM : ∀ᵐ ω ∂P, ∀ k, Continuous (fun t => M k t ω) := by
    filter_upwards [eM,cN] with ω he hn k
    exact (hn.comp (continuous_id.min continuous_const)).congr fun t => (he k t).symm
  have le : ∀ᵐ ω ∂P, ∀ k, (τ k ω : WithTop ℝ≥0) ≤ firstDiff (M k) N ω := by
    filter_upwards [eM] with ω he k
    refine le_iInf fun ⟨i,hi⟩ => WithTop.coe_le_coe.mpr ?_
    by_contra hlt
    exact hi (by rw [he,min_eq_left (not_le.mp hlt).le])
  refine ⟨N,fun k => firstDiff (M k) N,M,hN,cN.and eN,
    ⟨fun k => firstDiff_stopping (fun t => (hM k).stronglyMeasurable t) hN,?_⟩,hM,?_⟩
  · filter_upwards [hτ,le] with ω hω hl
    rw [WithTop.tendsto_nhds_top_iff]
    intro x
    filter_upwards [hω.eventually (eventually_gt_atTop x)] with k hk
    exact (WithTop.coe_lt_coe.mpr hk).trans_le (hl k)
  filter_upwards [eM,cN,cM,le] with ω he hn hm hl k t
  have agree {s : ℝ≥0} (hs : (s : WithTop ℝ≥0) < firstDiff (M k) N ω) : M k s ω = N s ω :=
    before_firstDiff (hm k) hn hs
  unfold stoppedProcess
  rcases lt_or_ge (t : WithTop ℝ≥0) (firstDiff (M k) N ω) with ht | ht
  · rw [min_eq_left ht.le]
    exact (agree ht).symm
  rw [min_eq_right ht]
  obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top ht)
  have hl' := hl k
  rw [← hb] at ht hl' agree ⊢
  have hbt : b ≤ t := WithTop.coe_le_coe.mp ht
  have hτb : τ k ω ≤ b := WithTop.coe_le_coe.mp hl'
  change N b ω = M k t ω
  rw [he k t,min_eq_right (hτb.trans hbt)]
  rcases hτb.eq_or_lt with h | h
  · rw [h]
  have hs : IsClosed {s : ℝ≥0 | N s ω = N (τ k ω) ω} := isClosed_eq hn continuous_const
  have sub : Ico (τ k ω) b ⊆ {s : ℝ≥0 | N s ω = N (τ k ω) ω} := by
    intro s hs
    have h₁ := agree (WithTop.coe_lt_coe.mpr hs.2)
    rw [he k s,min_eq_right hs.1] at h₁
    exact h₁.symm
  have H := hs.closure_subset_iff.mpr sub
  rw [closure_Ico h.ne] at H
  exact H (right_mem_Icc.mpr h.le)

/-- The preceding sequence can be made nondecreasing. -/
theorem localizing_mono {σ : ℕ → Ω → WithTop ℝ≥0}
    (h : IsPreLocalizingSequence ℱ.rightCont σ P) :
    IsLocalizingSequence ℱ.rightCont (fun k ω => ⨅ j ≥ k, σ j ω) P :=
  h.isLocalizingSequence_biInf

/-- It is enough that the test and its drift have continuous paths. -/
theorem LocalTest.localizing_of_paths {F G : ℝ → Ω → ℂ} (h : LocalTest P ℱ F G)
    (hf : ∀ᵐ ω ∂P, ContinuousOn (fun t => F t ω) (Ici 0))
    (hg : ∀ᵐ ω ∂P, ContinuousOn (fun t => G t ω) (Ici 0)) :
    LocalMartingale P ℱ F G :=
  h.localizing ((hf.and hg).mono fun _ hω => Patching.comp_continuous hω.1 hω.2)

end FlagAreas
