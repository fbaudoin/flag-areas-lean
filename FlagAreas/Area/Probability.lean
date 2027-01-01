module

public import FlagAreas.Area.Transfer

/-! Completeness for convergence in probability of real-valued sums. -/

open Filter Topology MeasureTheory Set

@[expose] public noncomputable section

namespace FlagAreas.Area

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

def Close (P : Measure Ω) (X Y : ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun N => P.real {ω | ε ≤ ‖X N ω - Y N ω‖}) atTop (𝓝 0)

variable {X Y Z : ℕ → Ω → ℝ}

omit [IsFiniteMeasure P] in
theorem Close.symm (h : Close P X Y) : Close P Y X := by
  intro ε hε
  simpa only [norm_sub_rev] using h ε hε

theorem Close.trans (h : Close P X Y) (k : Close P Y Z) : Close P X Z := by
  intro ε hε
  have H := (h _ (half_pos hε)).add (k _ (half_pos hε))
  rw [zero_add] at H
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun N => ?_) H
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  change ε ≤ ‖X N ω - Z N ω‖ at hω
  by_cases hx : ε/2 ≤ ‖X N ω - Y N ω‖
  · exact Or.inl hx
  right
  change ε/2 ≤ ‖Y N ω - Z N ω‖
  linarith [norm_sub_le_norm_sub_add_norm_sub (X N ω) (Y N ω) (Z N ω)]

def Stable (P : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  ∀ a b : ℕ → ℕ, Tendsto a atTop atTop → Tendsto b atTop atTop → Close P (X ∘ a) (X ∘ b)

omit [IsFiniteMeasure P] in
theorem Stable.threshold (h : Stable P X) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ i j, k ≤ i → k ≤ j → P.real {ω | ε ≤ ‖X i ω - X j ω‖} < ε := by
  by_contra! h'
  choose a b ha hb he using h'
  have H := h a b (tendsto_atTop_mono ha tendsto_id) (tendsto_atTop_mono hb tendsto_id) ε hε
  obtain ⟨i,hi⟩ := (H.eventually (gt_mem_nhds hε)).exists
  exact (he i).not_gt hi

theorem Stable.exists_limit (h : Stable P X) (hm : ∀ N, Measurable (X N)) :
    ∃ A, TendstoInMeasure P X atTop A := by
  let d (k : ℕ) := (1/2 : ℝ)^k
  have hd (k : ℕ) : 0 < d k := by unfold d; positivity
  choose K hK using fun k => h.threshold (hd k)
  let a (k : ℕ) := max k (max (K k) (K (k-1)))
  have ha : Tendsto a atTop atTop := tendsto_atTop_mono (fun k => le_max_left _ _) tendsto_id
  let B (k : ℕ) := {ω | d k ≤ ‖X (a k) ω - X (a (k+1)) ω‖}
  have hs : Summable (fun k => P.real (B k)) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (fun k =>
      (hK k _ _ ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _))).le) summable_geometric_two
  have hB : ∑' k, P (B k) ≠ ⊤ := by
    have H := ENNReal.ofReal_tsum_of_nonneg (fun k => measureReal_nonneg) hs
    simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] at H
    exact H ▸ ENNReal.ofReal_ne_top
  let A (ω : Ω) := limUnder atTop (fun k => X (a k) ω)
  have he : ∀ᵐ ω ∂P, Tendsto (fun k => X (a k) ω) atTop (𝓝 (A ω)) := by
    filter_upwards [ae_eventually_notMem hB] with ω hω
    obtain ⟨k,hk⟩ := eventually_atTop.mp hω
    apply tendsto_nhds_limUnder
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_summable_dist
    apply (summable_nat_add_iff k).mp
    refine Summable.of_nonneg_of_le (fun _ => dist_nonneg) (fun i => ?_)
      ((summable_nat_add_iff k).mpr summable_geometric_two)
    rw [dist_eq_norm]
    exact (not_le.mp (hk (i+k) (Nat.le_add_left _ _))).le
  have hl : TendstoInMeasure P (X ∘ a) atTop A :=
    tendstoInMeasure_of_tendsto_ae (fun k => (hm (a k)).aestronglyMeasurable) he
  refine ⟨A, tendstoInMeasure_iff_measureReal_norm.mpr ?_⟩
  exact (h id a tendsto_id ha).trans
    (Y := X ∘ a) (Z := fun _ => A) (tendstoInMeasure_iff_measureReal_norm.mp hl)


theorem Close.of_agree {A : Ω → ℝ} {D E : ℕ → ℕ → Ω → ℝ}
    (hx : ∀ i, Measurable (X i)) (hy : ∀ i, Measurable (Y i))
    (hd : ∀ k i, Measurable (D k i)) (he : ∀ k i, Measurable (E k i))
    (h : ∀ k, Close P (D k) (E k))
    (h₁ : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ᶠ i in atTop, D k i ω = A ω - X i ω)
    (h₂ : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ᶠ i in atTop, E k i ω = A ω - Y i ω) :
    Close P X Y := by
  have H : TendstoInMeasure P (fun N ω => X N ω - Y N ω) atTop (fun _ => 0) := by
    refine tendsto_of_agree (Z := fun k N ω => D k N ω - E k N ω) ?_ ?_ ?_
    · exact fun k N => measurableSet_eq_fun ((hd k _).sub (he k _))
        (measurable_const.sub ((hx _).sub (hy _)))
    · intro k
      rw [tendstoInMeasure_iff_measureReal_norm]
      simpa only [sub_zero] using (show ∀ ε : ℝ, 0 < ε → _ from h k)
    · filter_upwards [h₁,h₂] with ω hx' hy'
      filter_upwards [hx',hy'] with k hk hl
      filter_upwards [hk,hl] with N h₁' h₂'
      rw [h₁',h₂']
      abel
  intro ε hε
  simpa only [sub_zero] using tendstoInMeasure_iff_measureReal_norm.mp H ε hε

theorem Stable.of_agree {A : Ω → ℝ} {D : ℕ → ℕ → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) (hd : ∀ k i, Measurable (D k i))
    (h : ∀ k, Stable P (D k))
    (he : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ᶠ i in atTop, D k i ω = A ω - X i ω) :
    Stable P X := by
  intro a b ha hb
  exact Close.of_agree (A := A) (fun i => hm (a i)) (fun i => hm (b i))
    (fun k i => hd k (a i)) (fun k i => hd k (b i)) (fun k => h k a b ha hb)
    (he.mono fun _ hω => hω.mono fun _ hk => ha.eventually hk)
    (he.mono fun _ hω => hω.mono fun _ hk => hb.eventually hk)

end FlagAreas.Area
