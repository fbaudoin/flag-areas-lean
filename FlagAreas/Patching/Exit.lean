module

public import FlagAreas.Patching.Stopping

/-! Localizing a continuous process by its norm at rational times. -/

open Filter Topology MeasureTheory Set
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Patching

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 m}
    {Y : ℝ → Ω → ℂ} {x : Ω} {C t : ℝ}

def alarms (Y : ℝ → Ω → ℂ) (C : ℝ) (k : ℕ) (x : Ω) : Set ℝ :=
  insert (k : ℝ) {t | ∃ q : ℚ, t = q ∧ 0 ≤ t ∧ C + k < ‖Y t x‖}

def exit (Y : ℝ → Ω → ℂ) (C : ℝ) (k : ℕ) (x : Ω) := sInf (alarms Y C k x)

omit m in
theorem alarm_lower (Y : ℝ → Ω → ℂ) (C : ℝ) (k : ℕ) (x : Ω) :
    0 ∈ lowerBounds (alarms Y C k x) := by
  rintro a (rfl|⟨q,_,h,_⟩)
  · positivity
  exact h

theorem exit_past (h : Observed ℱ Y) (C : ℝ) (k : ℕ) : Past ℱ (exit Y C k) := by
  refine ⟨fun x => le_csInf (insert_nonempty _ _) (alarm_lower Y C k x),?_⟩
  intro s hs
  by_cases hk : (k : ℝ) < s
  · have H (x : Ω) : exit Y C k x < s :=
      lt_of_le_of_lt (csInf_le ⟨0,alarm_lower Y C k x⟩ (mem_insert _ _)) hk
    simp [H]
  let I := {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < s}
  have e : {x | exit Y C k x < s} =
      ⋃ q : I, {x | C + k < ‖Y (q.val : ℝ) x‖} := by
    ext x
    simp only [mem_ofPred,mem_iUnion]
    constructor
    · intro he
      obtain ⟨a,ha,ha'⟩ := exists_lt_of_csInf_lt
        (show (alarms Y C k x).Nonempty from insert_nonempty _ _) he
      rcases ha with rfl|⟨q,rfl,hq,hq'⟩
      · exact (hk ha').elim
      exact ⟨⟨q,hq,ha'⟩,hq'⟩
    rintro ⟨q,hq⟩
    exact lt_of_le_of_lt (csInf_le ⟨0,alarm_lower Y C k x⟩
      (Or.inr ⟨q.val,rfl,q.property.1,hq⟩)) q.property.2
  rw [e]
  apply MeasurableSet.iUnion
  intro q
  let _ := ℱ (q.val : ℝ).toNNReal
  exact ℱ.mono (Real.toNNReal_mono q.property.2.le) _
    (measurableSet_lt measurable_const (h _ q.property.1).norm)

omit m in
theorem before_exit (hc : ContinuousOn (fun s => Y s x) (Ici 0))
    (h0 : ‖Y 0 x‖ ≤ C) (k : ℕ) (ht : 0 ≤ t) (he : t ≤ exit Y C k x) :
    ‖Y t x‖ ≤ C + k := by
  rcases ht.eq_or_lt with h|h
  · rw [← h]
    exact h0.trans (le_add_of_nonneg_right (by positivity))
  by_contra! hbig
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp (hc.norm t ht) _ (sub_pos.mpr hbig)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (max_lt h (sub_lt_self t hδ))
  have hq0 := (le_max_left _ _).trans hq.le
  have H := hd (show (q : ℝ) ∈ Ici 0 from hq0) (by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [le_max_right 0 (t-δ)])
  rw [Real.dist_eq,abs_lt] at H
  have hq1 : C + k < ‖Y q x‖ := by linarith [H.1]
  exact (not_lt.mpr he) (lt_of_le_of_lt (csInf_le ⟨0,alarm_lower Y C k x⟩
    (Or.inr ⟨q,rfl,hq0,hq1⟩)) hq')

omit m in
theorem exit_escape (hc : ContinuousOn (fun s => Y s x) (Ici 0)) (C : ℝ) :
    Tendsto (fun k => exit Y C k x) atTop atTop := by
  refine tendsto_atTop.2 fun T => ?_
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.mono (show Icc 0 T ⊆ Ici 0 from Icc_subset_Ici_self))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (D-C))] with k hk hk'
  apply le_csInf (insert_nonempty _ _)
  rintro a (rfl|⟨q,_,ha,h⟩)
  · exact hk
  by_contra! h'
  linarith [hD a ⟨ha,h'.le⟩]

end FlagAreas.Patching
