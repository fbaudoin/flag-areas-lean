module

public import FlagAreas.Driver.Interval

/-! Approximation of stochastic increments on fixed cells of a coarse mesh. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {X : ℝ → Ω → ℝ} {H : Mat n → ℝ} [IsProbabilityMeasure P]

def clipped (M : Mesh T) (hs : 0 ≤ s) (ht : s ≤ t) (hT : t ≤ T) : Mesh (t-s) where
  size := M.size
  time N j := clip s t (M.time N j) - s
  start N := by simp [clip,M.start,min_eq_right (hs.trans ht),max_eq_left hs]
  mono _ N _ _ h := sub_le_sub (max_le_max le_rfl
    (min_le_min le_rfl (M.mono (hs.trans (ht.trans hT)) N h))) le_rfl
  bound _ N := sub_le_sub (clip_mem ht _).2 le_rfl
  finish := by
    filter_upwards [M.finish] with N hN
    rw [clip,hN,min_eq_left hT,max_eq_right ht]
  fine _ ε he := by
    filter_upwards [M.fine (hs.trans (ht.trans hT)) ε he] with N hN j hj
    have H := hN j hj
    rw [Real.dist_eq] at H ⊢
    rw [sub_sub_sub_cancel_right]
    unfold clip
    exact (abs_max_sub_max_le_max _ _ _ _).trans_lt (max_lt (by simpa using he)
      ((abs_min_sub_min_le_max _ _ _ _).trans_lt (max_lt (by simpa using he) H)))

def cellSum (F : Frame n → Frame n → ℝ) (U : ℝ → Ω → Frame n)
    (M : Mesh T) (s t : ℝ) (N : ℕ) (x : Ω) :=
  ∑ j ∈ Finset.range (M.size N),
    F (U (clip s t (M.time N j)) x) (U (clip s t (M.time N (j+1))) x)

theorem Integral.cell (h : Integral P ℱ U f X) (hs : 0 ≤ s) (ht : s ≤ t)
    (hT : t ≤ T) (M : Mesh T) :
    TendstoInMeasure P (cellSum (view f) U M s t) atTop (fun x => X t x - X s x) := by
  have k := h.interval hs (sub_nonneg.mpr ht) (clipped M hs ht hT)
  rw [sub_add_cancel] at k
  apply k.congr_left
  intro N
  filter_upwards with x
  have e (j : ℕ) : shifted U s x ((clipped M hs ht hT).time N j) =
      U (clip s t (M.time N j)) x := by
    rw [shift_eval hs ((clipped M hs ht hT).nonneg (sub_nonneg.mpr ht) _ _)]
    simp [clipped]
  simp only [meshSum,increments,e,cellSum]
  rfl


def ito (H : Mat n → ℝ) (U : ℝ → Ω → Frame n) (X : ℝ → Ω → ℝ)
    (M : Mesh T) (N : ℕ) (x : Ω) :=
  ∑ i ∈ Finset.range (M.size N), H (U (M.time N i) x) *
    (X (M.time N (i+1)) x - X (M.time N i) x)

def splitSum (H : Mat n → ℝ) (f : Mat n × Mat n → ℝ) (U : ℝ → Ω → Frame n)
    (M L : Mesh T) (N k : ℕ) (x : Ω) :=
  ∑ i ∈ Finset.range (M.size N), H (U (M.time N i) x) *
    cellSum (view f) U L (M.time N i) (M.time N (i+1)) k x

theorem Integral.split (h : Integral P ℱ U f X) (hH : Continuous H)
    (ht : 0 ≤ T) (M L : Mesh T) (N : ℕ) :
    TendstoInMeasure P (splitSum H f U M L N) atTop (ito H U X M N) := by
  have hc : CompactSpace (Frame n) := inferInstance
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (show Continuous (fun V : Frame n => H V) from hH.comp continuous_subtypeVal).continuousOn
  exact sum _ fun i hi => mul
    (h.cell (M.nonneg ht N i) (M.step ht N i) (M.mem ht (Finset.mem_range.mp hi)).2 L)
    (fun x => H (U (M.time N i) x)) (C := |C| + 1) (by positivity)
    (fun _ => (hC _ (mem_univ _)).trans (by linarith [le_abs_self C]))

theorem diagonal {F : ℕ → ℕ → Ω → ℝ} {Y : ℕ → Ω → ℝ}
    (h : ∀ i, TendstoInMeasure P (F i) atTop (Y i)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ Close P (fun i => F i (k i)) Y := by
  let r (i : ℕ) := 1 / ((i:ℝ)+1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (i : ℕ) : 0 < r i := by unfold r; positivity
  have H (i : ℕ) : ∃ k ≥ i, P.real {x | r i ≤ ‖F i k x - Y i x‖} < r i := by
    have H := (tendstoInMeasure_iff_measureReal_norm.mp (h i) _ (hp i)).eventually
      (gt_mem_nhds (hp i))
    exact ((eventually_ge_atTop i).and H).exists
  choose k hk he using H
  refine ⟨k,tendsto_atTop_mono hk tendsto_id,fun ε hε => ?_⟩
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ hr
  filter_upwards [hr.eventually (gt_mem_nhds hε)] with i hi
  exact (measureReal_mono (fun x hx => le_trans (le_of_lt hi) hx)).trans (he i).le

end FlagAreas.Driver
