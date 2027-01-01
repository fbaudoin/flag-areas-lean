module

public import FlagAreas.Construction.Limit
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! A measurable criterion for extending a path from nonnegative dyadics. -/

open Filter Topology MeasureTheory Set FlagAreas.Construction FlagAreas.Construction.Dyadic

@[expose] public noncomputable section

namespace FlagAreas.PathArea

variable {S : Type*} [MetricSpace S] {x : ℝ → S}

def Regular (x : ℝ → S) : Prop :=
  ∀ m k : ℕ, ∃ d : ℕ, ∀ n i l j : ℕ, point n i ≤ m → point l j ≤ m →
    dist (point n i) (point l j) < mesh d →
    dist (x (point n i)) (x (point l j)) ≤ mesh k

theorem regular_of_continuous {y : ℝ → S} (hy : ContinuousOn y (Ici 0))
    (h : ∀ n i, x (point n i) = y (point n i)) : Regular x := by
  intro m k
  have hc := hy.mono (show Icc 0 (m:ℝ) ⊆ Ici 0 from fun _ ht => ht.1)
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) _ (mesh_pos k)
  obtain ⟨d,hde⟩ := (mesh_zero.eventually (gt_mem_nhds hd)).exists
  refine ⟨d,fun n i l j hi hj he => ?_⟩
  rw [h,h]
  exact (hδ _ ⟨by unfold point; positivity,hi⟩ _ ⟨by unfold point; positivity,hj⟩
    (he.trans hde)).le

variable [CompleteSpace S] [Nonempty S]

theorem Regular.converges (hx : Regular x) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => x (sample n t)) atTop (𝓝 (version x t)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := (mesh_zero.eventually (gt_mem_nhds hε)).exists
  obtain ⟨m,hm⟩ := exists_nat_gt t
  obtain ⟨d,hd⟩ := hx m k
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (sample_limit ht).cauchySeq _ (mesh_pos d)
  exact ⟨N,fun i hi j hj => (hd i (idx i t) j (idx j t)
    ((sample_bounds i ht).1.2.trans hm.le) ((sample_bounds j ht).1.2.trans hm.le)
    (hN i hi j hj)).trans_lt hk⟩

theorem Regular.continuous (hx : Regular x) : ContinuousOn (version x) (Ici 0) := by
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := (mesh_zero.eventually (gt_mem_nhds hε)).exists
  obtain ⟨m,hm⟩ := exists_nat_gt t
  obtain ⟨d,hd⟩ := hx m k
  refine ⟨min (mesh d) (m-t), lt_min (mesh_pos _) (sub_pos.mpr hm), ?_⟩
  intro s hs he
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp he
  have hsm : s ≤ m := by rw [Real.dist_eq, abs_lt] at h₂; linarith
  apply lt_of_le_of_lt _ hk
  apply le_of_tendsto ((hx.converges hs).dist (hx.converges ht))
  filter_upwards [((sample_limit hs).dist (sample_limit ht)).eventually
    (gt_mem_nhds h₁)] with n hn
  exact hd n (idx n s) n (idx n t) ((sample_bounds n hs).1.2.trans hsm)
    ((sample_bounds n ht).1.2.trans hm.le) hn

omit [CompleteSpace S] in
theorem version_eq {y : ℝ → S} (hy : ContinuousOn y (Ici 0))
    (h : ∀ n i, x (point n i) = y (point n i)) {t : ℝ} (ht : 0 ≤ t) :
    version x t = y t := by
  have H := (hy t ht).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨sample_limit ht,Eventually.of_forall
      fun n => (sample_bounds n ht).1.1⟩)
  exact (H.congr' (Eventually.of_forall fun n => (h n (idx n t)).symm)).limUnder_eq

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] {X : ℝ → Ω → S}

omit [Nonempty S] [CompleteSpace S] in
theorem measurable_regular (hm : ∀ t, 0 ≤ t → Measurable (X t)) :
    MeasurableSet {ω | Regular (fun t => X t ω)} := by
  have H (n i) := hm (point n i) (by unfold point; positivity)
  simp only [Regular,ofPred_forall,ofPred_exists]
  refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun k =>
    MeasurableSet.iUnion fun d => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun l =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le ((H n i).dist (H l j)) measurable_const

theorem measurable_version (hm : ∀ t, 0 ≤ t → Measurable (X t)) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun ω => version (fun r => X r ω) t) :=
  (StronglyMeasurable.limUnder (l := atTop) fun n =>
    (hm _ (sample_bounds n ht).1.1).stronglyMeasurable).measurable

end FlagAreas.PathArea
