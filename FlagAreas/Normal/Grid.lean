module

public import FlagAreas.Normal.Feller

/-! Rounding a finite stopping time up to a countable grid. -/

open Filter Topology MeasureTheory Set
open scoped NNReal Function

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {τ : Ω → ℝ≥0} {A : Set Ω}

def Known (ℱ : Filtration ℝ≥0 m) (τ : Ω → ℝ≥0) (A : Set Ω) :=
  ∀ s, MeasurableSet[ℱ s] (A ∩ {x | τ x ≤ s})

def tick (k j : ℕ) : ℝ := j / ((k:ℝ)+1)

def slot (k : ℕ) (u : ℝ≥0) := ⌈(u:ℝ) * ((k:ℝ)+1)⌉₊

theorem tick_nonneg (k j : ℕ) : 0 ≤ tick k j := by unfold tick; positivity

theorem slot_le (k j : ℕ) (u : ℝ≥0) :
    slot k u ≤ j ↔ u ≤ (tick k j).toNNReal := by
  rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ (tick_nonneg k j),slot,Nat.ceil_le,tick,
    le_div_iff₀ (by positivity : 0 < (k:ℝ)+1)]

theorem tick_limit (u : ℝ≥0) : Tendsto (fun k => tick k (slot k u)) atTop (𝓝 (u:ℝ)) := by
  have H : Tendsto (fun k : ℕ => 1 / ((k:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun k : ℕ => (u:ℝ) + 1 / ((k:ℝ)+1)) atTop (𝓝 (u:ℝ)) by
      simpa using H.const_add (u:ℝ)) ?_ ?_
  · intro k
    exact (le_div_iff₀ (by positivity : 0 < (k:ℝ)+1)).mpr (Nat.le_ceil _)
  intro k
  unfold tick slot
  rw [div_le_iff₀ (by positivity : 0 < (k:ℝ)+1),add_mul,div_mul_cancel₀ _ (by positivity)]
  exact (Nat.ceil_lt_add_one (by positivity)).le

def sliceAt (τ : Ω → ℝ≥0) (A : Set Ω) (k j : ℕ) :=
  A ∩ {x | slot k (τ x) = j}

theorem Known.slice (h : Known ℱ τ A) (k j : ℕ) :
    MeasurableSet[ℱ (tick k j).toNNReal] (sliceAt τ A k j) := by
  have H (j : ℕ) : MeasurableSet[ℱ (tick k j).toNNReal]
      (A ∩ {x | slot k (τ x) ≤ j}) := by
    simp_rw [slot_le]
    exact h _
  cases j with
  | zero => simpa [sliceAt] using H 0
  | succ j =>
    have he : sliceAt τ A k (j+1) = (A ∩ {x | slot k (τ x) ≤ j+1}) \
        (A ∩ {x | slot k (τ x) ≤ j}) := by
      ext x
      simp only [sliceAt,mem_inter_iff,mem_ofPred_eq,Set.mem_sdiff]
      by_cases hx : x ∈ A <;> simp [hx]; omega
    rw [he]
    have hle : tick k j ≤ tick k (j+1) := by unfold tick; gcongr; omega
    exact (H _).diff (ℱ.mono (Real.toNNReal_mono hle) _ (H j))

def rounded (τ : Ω → ℝ≥0) (k : ℕ) (x : Ω) := tick k (slot k (τ x))

theorem rounded_meas {E : Type*} [MeasurableSpace E]
    (h : Known ℱ τ univ) {f : ℝ → Ω → E} (hm : ∀ t, 0 ≤ t → Measurable (f t)) (k : ℕ) :
    Measurable (fun x => f (rounded τ k x) x) := by
  intro B hB
  have he : (fun x => f (rounded τ k x) x) ⁻¹' B =
      ⋃ j, sliceAt τ univ k j ∩ f (tick k j) ⁻¹' B := by
    ext x
    simp [sliceAt,rounded]
  rw [he]
  exact MeasurableSet.iUnion fun j =>
    (ℱ.le _ _ (h.slice k j)).inter (hm _ (tick_nonneg k j) hB)

omit m in
theorem slice_union (τ : Ω → ℝ≥0) (A : Set Ω) (k : ℕ) :
    ⋃ j, sliceAt τ A k j = A := by
  ext x
  simp [sliceAt]

omit m in
theorem slice_disjoint (τ : Ω → ℝ≥0) (A : Set Ω) (k : ℕ) :
    Pairwise (Disjoint on sliceAt τ A k) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.2.symm.trans hj.2)

variable [IsProbabilityMeasure P]

theorem grid_integral (h : Known ℱ τ univ) (ha : Known ℱ τ A)
    {f : ℝ → Ω → ℂ} (hm : ∀ t, 0 ≤ t → Measurable (f t))
    {C : ℝ} (hb : ∀ t, 0 ≤ t → ∀ x, ‖f t x‖ ≤ C) (k : ℕ) :
    (∫ x in A, f (rounded τ k x) x ∂P) =
      ∑' j, ∫ x in sliceAt τ A k j, f (tick k j) x ∂P := by
  have hi : Integrable (fun x => f (rounded τ k x) x) P :=
    (integrable_const C).mono' (rounded_meas h hm k).aestronglyMeasurable
      (.of_forall fun _ => hb _ (tick_nonneg _ _) _)
  have he := integral_iUnion (fun j => ℱ.le _ _ (ha.slice k j)) (slice_disjoint τ A k)
    hi.integrableOn
  rw [slice_union] at he
  rw [he]
  apply tsum_congr
  intro j
  apply setIntegral_congr_fun (ℱ.le _ _ (ha.slice k j))
  intro x hx
  change f (tick k (slot k (τ x))) x = f (tick k j) x
  rw [show slot k (τ x) = j from hx.2]

theorem grid_limit (h : Known ℱ τ univ) (ha : Known ℱ τ A)
    {f : ℝ → Ω → ℂ} (hm : ∀ t, 0 ≤ t → Measurable (f t))
    {C : ℝ} (hb : ∀ t, 0 ≤ t → ∀ x, ‖f t x‖ ≤ C)
    (hc : ∀ᵐ x ∂P, ContinuousOn (fun t => f t x) (Ici 0)) :
    Tendsto (fun k => ∑' j, ∫ x in sliceAt τ A k j, f (tick k j) x ∂P)
      atTop (𝓝 (∫ x in A, f (τ x) x ∂P)) := by
  simp_rw [← grid_integral h ha hm hb]
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun k => (rounded_meas h hm k).aestronglyMeasurable) (integrable_const C)
    (fun k => .of_forall fun x => hb _ (tick_nonneg _ _) x) (ae_restrict_of_ae ?_)
  filter_upwards [hc] with x hx
  exact (hx (τ x) (τ x).val_nonneg).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨tick_limit (τ x),.of_forall fun _ => tick_nonneg _ _⟩)

end FlagAreas.Normal
