module

public import FlagAreas.Stratonovich.Bracket
public import FlagAreas.Driver.Ratios
public import FlagAreas.Rotate.Pair

/-! Removing chart cutoffs on a whole compact time interval. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Variation

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {M : Mesh T} {r : Fin n} [IsProbabilityMeasure P]

open TopologicalSpace

def within (r : Fin n) (U : ℝ → Ω → Frame n) (T : ℝ) (k : ℕ) :=
  {x | ∀ j, scale k ≤ ‖pivotProduct r (U (min T (denseSeq ℝ≥0 j : ℝ)) x)‖}

omit [IsProbabilityMeasure P] in
theorem within_meas (p : ContinuousFrame P ℱ U) (r : Fin n) (ht : 0 ≤ T) (k : ℕ) :
    MeasurableSet (within r U T k) := by
  simp only [within,ofPred_forall]
  refine MeasurableSet.iInter fun j => measurableSet_le measurable_const ?_
  exact (((pivotProduct_smooth r).continuous.comp continuous_subtypeVal).comp_stronglyMeasurable
    ((frame_observed p _ (le_min ht (denseSeq ℝ≥0 j).coe_nonneg)).mono (ℱ.le _))).measurable.norm

omit m in
theorem within_all {x : Ω} {k : ℕ} (h : ContinuousOn (fun s => U s x) (Ici 0))
    (ht : 0 ≤ T) (hx : x ∈ within r U T k) (hs : s ∈ Icc 0 T) :
    scale k ≤ ‖pivotProduct r (U s x)‖ := by
  have hc : Continuous (fun a : ℝ≥0 => ‖pivotProduct r (U (min T a) x)‖) :=
    (((pivotProduct_smooth r).continuous.comp continuous_subtypeVal).comp
      (h.comp_continuous (continuous_const.min NNReal.continuous_coe)
        fun a => le_min ht a.val_nonneg)).norm
  have H := (denseRange_denseSeq ℝ≥0).induction_on (⟨s,hs.1⟩ : ℝ≥0)
    (p := fun a => scale k ≤ ‖pivotProduct r (U (min T a) x)‖)
    (isClosed_le continuous_const hc) hx
  change scale k ≤ ‖pivotProduct r (U (min T s) x)‖ at H
  rwa [min_eq_right hs.2] at H

theorem within_prob (p : ContinuousFrame P ℱ U) (h : Inside P U r) (ht : 0 ≤ T) :
    Tendsto (fun k => P.real (within r U T k)ᶜ) atTop (𝓝 0) := by
  apply rare (fun k => (within_meas p r ht k).compl)
  filter_upwards [p.paths,h] with x hx h'
  have hc : ContinuousOn (fun s => ‖pivotProduct r (U s x)‖) (Icc 0 T) :=
    (((pivotProduct_smooth r).continuous.comp continuous_subtypeVal).comp_continuousOn
      (hx.mono Icc_subset_Ici_self)).norm
  obtain ⟨t,ht',hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht) hc
  have hz : pivotProduct r (U t x) ≠ 0 := (pivotProduct_ne r _).mpr (h' t ht'.1)
  filter_upwards [Rotate.scale_zero.eventually (gt_mem_nhds (norm_pos_iff.mpr hz))] with k hk
  exact not_not.mpr (show x ∈ within r U T k from fun j =>
    le_trans (le_of_lt hk) (hmin ⟨le_min ht (denseSeq ℝ≥0 j).coe_nonneg,min_le_left _ _⟩))

theorem localize (p : ContinuousFrame P ℱ U) (h : Inside P U r) (ht : 0 ≤ T)
    {Z : ℕ → ℕ → Ω → ℝ} {W : ℕ → Ω → ℝ} {Y : ℕ → Ω → ℝ} {V : Ω → ℝ}
    (hz : ∀ k, TendstoInMeasure P (Z k) atTop (W k))
    (he : ∀ k N x, (∀ s ∈ Icc 0 T, scale k ≤ ‖pivotProduct r (U s x)‖) →
      Z k N x = Y N x ∧ W k x = V x) :
    TendstoInMeasure P Y atTop V := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun _ =>
    h.trans_le measureReal_nonneg, ?_⟩
  intro η hη
  obtain ⟨k,hk⟩ := ((within_prob p h ht).eventually (gt_mem_nhds (half_pos hη))).exists
  have K := tendstoInMeasure_iff_measureReal_norm.mp (hz k) ε hε
  filter_upwards [K.eventually (gt_mem_nhds (half_pos hη))] with N hn
  have H := add_lt_add hk hn
  rw [add_halves] at H
  refine lt_of_le_of_lt ((ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)).trans
    (measureReal_union_le _ _)) H
  filter_upwards [p.paths] with x hc hx
  by_cases hs : x ∈ within r U T k
  · right
    obtain ⟨h₁,h₂⟩ := he k N x (fun _ hu => within_all hc ht hs hu)
    change ε ≤ ‖Z k N x - W k x‖
    rw [h₁,h₂]
    exact hx
  exact Or.inl hs

end FlagAreas.Variation
