module

public import FlagAreas.Area.Vanishing

/-! Removing an auxiliary cutoff in a limit in probability. -/

open Filter Topology MeasureTheory Set

@[expose] public noncomputable section

namespace FlagAreas.Area

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

theorem rare {B : ℕ → Set Ω} (hb : ∀ i, MeasurableSet (B i))
    (he : ∀ᵐ ω ∂P, ∀ᶠ i in atTop, ω ∉ B i) :
    Tendsto (fun i => P.real (B i)) atTop (𝓝 0) := by
  let f (i : ℕ) := (B i).indicator (1 : Ω → ℝ)
  have hl : ∀ᵐ ω ∂P, Tendsto (fun i => f i ω) atTop (𝓝 0) :=
    he.mono fun ω h => tendsto_const_nhds.congr' (h.mono fun _ hi =>
      (indicator_of_notMem hi _).symm)
  have H := tendsto_integral_of_dominated_convergence (F := f) (fun _ => (1 : ℝ))
    (fun i => ((measurable_const (a := (1 : ℝ))).indicator (hb i)).aestronglyMeasurable)
    (integrable_const _) (fun i => Eventually.of_forall fun ω => by
      by_cases h : ω ∈ B i <;> simp [f,h]) hl
  simpa only [f, integral_indicator_one (hb _), integral_zero] using H

theorem tail_of_agree {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {Z : ℕ → ℕ → Ω → ℝ}
    (hm : ∀ k N, MeasurableSet {ω | Z k N ω = Y ω - X N ω})
    {ε η : ℝ} (hη : 0 < η)
    (hz : ∀ k, ∀ᶠ N in atTop, P.real {ω | ε ≤ ‖Z k N ω‖} < η / 3)
    (he : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ᶠ N in atTop, Z k N ω = Y ω - X N ω) :
    ∀ᶠ N in atTop, P.real {ω | ε ≤ ‖X N ω - Y ω‖} < η := by
  let A (k : ℕ) := {ω | ∀ᶠ N in atTop, Z k N ω = Y ω - X N ω}
  have ha (k : ℕ) : MeasurableSet (A k) := by
    rw [show A k = ⋃ m, ⋂ N, ⋂ (_ : N ≥ m), {ω | Z k N ω = Y ω - X N ω}
      by ext ω; simp [A, eventually_atTop]]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun N =>
      MeasurableSet.iInter fun _ => hm k N
  have H := rare (P := P) (fun k => (ha k).compl)
    (he.mono fun _ h => h.mono fun _ h' => not_not.mpr h')
  have h3 : 0 < η / 3 := by positivity
  obtain ⟨k,hk⟩ := (H.eventually (gt_mem_nhds h3)).exists
  let B (N : ℕ) := A k ∩ {ω | Z k N ω = Y ω - X N ω}ᶜ
  have hb : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ω ∉ B N := by
    refine Eventually.of_forall fun ω => ?_
    by_cases h : ω ∈ A k
    · exact Eventually.mono h fun _ hn hh => hh.2 hn
    · exact Eventually.of_forall fun _ hh => h hh.1
  have L := rare (fun N => (ha k).inter (hm k N).compl) hb
  filter_upwards [L.eventually (gt_mem_nhds h3), hz k] with N hN hN'
  let C := {ω | ε ≤ ‖Z k N ω‖}
  have hs : {ω | ε ≤ ‖X N ω - Y ω‖} ⊆ (A k)ᶜ ∪ B N ∪ C := by
    intro ω h
    by_cases ha' : ω ∈ A k
    · by_cases he' : Z k N ω = Y ω - X N ω
      · right
        change ε ≤ ‖Z k N ω‖
        rwa [he', norm_sub_rev]
      · exact Or.inl (Or.inr ⟨ha',he'⟩)
    · exact Or.inl (Or.inl ha')
  refine (measureReal_mono hs).trans_lt ((measureReal_union_le _ _).trans_lt ?_)
  refine (add_le_add_left (measureReal_union_le _ _) _).trans_lt ?_
  change P.real (A k)ᶜ < η / 3 at hk
  change P.real (B N) < η / 3 at hN
  change P.real C < η / 3 at hN'
  linarith

theorem tendsto_of_agree {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {Z : ℕ → ℕ → Ω → ℝ}
    (hm : ∀ k N, MeasurableSet {ω | Z k N ω = Y ω - X N ω})
    (hz : ∀ k, TendstoInMeasure P (Z k) atTop (fun _ => 0))
    (he : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ᶠ N in atTop, Z k N ω = Y ω - X N ω) :
    TendstoInMeasure P X atTop Y := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun _ =>
    h.trans_le measureReal_nonneg, ?_⟩
  intro η hη
  refine tail_of_agree hm hη (fun k => ?_) he
  have K := tendstoInMeasure_iff_measureReal_norm.mp (hz k) ε hε
  simpa only [sub_zero] using K.eventually (gt_mem_nhds (show 0 < η/3 by positivity))

end FlagAreas.Area
