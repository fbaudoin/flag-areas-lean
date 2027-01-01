module

public import FlagAreas.Localization

/-! A maximal estimate at finite and countably many observation times.
The martingale only needs to be nonnegative at the terminal time. -/

open MeasureTheory Set Filter Topology
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}

private theorem first_crossing (hM : Martingale M ℱ P) (r : ℝ) (T : ℝ≥0)
    (s : Finset ℝ≥0) (hs : ∀ i ∈ s, i ≤ T) :
    r * P.real (⋃ i ∈ s, {ω | r ≤ M i ω}) ≤
      ∫ ω in (⋃ i ∈ s, {ω | r ≤ M i ω}), M T ω ∂P := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s hi ih =>
    let U := ⋃ j ∈ s, {ω | r ≤ M j ω}
    let V := {ω | r ≤ M i ω} \ U
    have hu : MeasurableSet[ℱ i] U := by
      exact s.finite_toSet.measurableSet_biUnion fun j hj =>
        (ℱ.mono (hi j hj).le) _ (measurableSet_le measurable_const
          (hM.stronglyMeasurable j).measurable)
    have hv : MeasurableSet[ℱ i] V :=
      (measurableSet_le measurable_const (hM.stronglyMeasurable i).measurable).diff hu
    have hv' : MeasurableSet V := ℱ.le i _ hv
    have e : (⋃ j ∈ insert i s, {ω | r ≤ M j ω}) = U ∪ V := by
      rw [Finset.set_biUnion_insert]
      unfold V U
      rw [union_sdiff_self, union_comm]
    have hd : Disjoint U V := disjoint_sdiff_right
    rw [e, measureReal_union (μ := P) hd hv' (measure_ne_top P U) (measure_ne_top P V), setIntegral_union hd hv'
      (hM.integrable T).integrableOn (hM.integrable T).integrableOn, mul_add]
    refine add_le_add (ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))) ?_
    rw [← hM.setIntegral_eq (hs i (Finset.mem_insert_self _ _)) hv]
    exact setIntegral_ge_of_const_le_real hv' (measure_ne_top P V)
      (fun ω h => h.1) (hM.integrable i).integrableOn

theorem maximal_countable (hM : Martingale M ℱ P) (r : ℝ) (T : ℝ≥0)
    (hT : ∀ᵐ ω ∂P, 0 ≤ M T ω)
    {ι : Type*} [Countable ι] (u : ι → ℝ≥0) (hu : ∀ i, u i ≤ T) :
    r * P.real (⋃ i, {ω | r ≤ M (u i) ω}) ≤ ∫ ω, M T ω ∂P := by
  classical
  let S (s : Finset ι) := ⋃ i ∈ s.image u, {ω | r ≤ M i ω}
  have mono : Monotone S := fun _ _ h => biUnion_subset_biUnion_left
    (Finset.coe_subset.mpr (Finset.image_mono u h))
  have eq : (⋃ s, S s) = ⋃ i, {ω | r ≤ M (u i) ω} := by
    ext ω
    simp [S]
    exact ⟨fun ⟨_,i,_,h⟩ => ⟨i,h⟩, fun ⟨i,h⟩ => ⟨{i},i,by simp,h⟩⟩
  have lim := (ENNReal.tendsto_toReal (measure_ne_top P (⋃ s, S s))).comp
    (tendsto_measure_iUnion_atTop (μ := P) mono)
  rw [← eq]
  apply le_of_tendsto (lim.const_mul r)
  apply Eventually.of_forall
  intro s
  apply (first_crossing hM r T (s.image u) ?_).trans
  · exact setIntegral_le_integral (hM.integrable T) hT
  · intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact hu i

/-- If an event eventually implies each event in a sequence with uniformly
bounded probability, the same bound applies to the original event. -/
private theorem eventual_cover_bound {S : Set Ω} {U : ℕ → Set Ω} {r b : ℝ} (hr : 0 ≤ r)
    (cover : ∀ᵐ ω ∂P, ω ∈ S → ∀ᶠ k in atTop, ω ∈ U k)
    (bound : ∀ k, r * P.real (U k) ≤ b) : r * P.real S ≤ b := by
  let V (k : ℕ) := {ω | ∀ l, k ≤ l → ω ∈ U l}
  have mono : Monotone V := fun _ _ h _ hω l hl => hω l (h.trans hl)
  have incl : S ≤ᵐ[P] ⋃ k, V k := by
    filter_upwards [cover] with ω h
    intro hω
    exact mem_iUnion.mpr (eventually_atTop.mp (h hω))
  have lim := (ENNReal.tendsto_toReal (measure_ne_top P (⋃ k, V k))).comp
    (tendsto_measure_iUnion_atTop (μ := P) mono)
  refine (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae incl)) hr).trans ?_
  apply le_of_tendsto (lim.const_mul r)
  apply Eventually.of_forall
  intro k
  exact (mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) (s₁ := V k)
    (s₂ := U k) (fun _ h => h k le_rfl)) hr).trans (bound k)

/-- Control a continuous observable using a shifted compensated martingale.
The comparison with the observable is needed only on the chosen horizon. -/
theorem LocalTest.maximal {F G : ℝ → Ω → ℝ} (loc : LocalTest P ℱ F G)
    {r C f₀ : ℝ} (hr : 0 ≤ r) (T : ℝ≥0)
    (init : ∀ᵐ ω ∂P, F 0 ω = f₀)
    (paths : ∀ᵐ ω ∂P, ContinuousOn (fun s => F s ω) (Ici 0))
    (major : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) T,
      max 0 (F s ω) ≤ compensated F G s ω + C) :
    r * P.real {ω | ∃ s ∈ Icc (0 : ℝ) T, r < F s ω} ≤ f₀ + C := by
  obtain ⟨τ, hτ, M, hm, heq⟩ := loc
  have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, T.2⟩⟩
  let d := TopologicalSpace.denseSeq (Icc (0 : ℝ) T)
  let u (i : ℕ) : ℝ≥0 := ⟨d i, (d i).2.1⟩
  let N (k : ℕ) (s : ℝ≥0) (ω : Ω) :=
    M k s ω + C
  have hN (k : ℕ) : Martingale (N k) ℱ P := (hm k).add (martingale_const ℱ P C)
  refine eventual_cover_bound (U := fun k => ⋃ i, {ω | r ≤ N k (u i) ω}) hr ?_ ?_
  · filter_upwards [hτ, paths, major, heq] with ω hω hc hmaj hEq
    rintro ⟨s, hs, hF⟩
    have H : Continuous (fun t : Icc (0 : ℝ) T => F t ω) :=
      hc.comp_continuous continuous_subtypeVal (fun t => t.2.1)
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq (Icc (0 : ℝ) T)).exists_mem_open
      (isOpen_lt (continuous_const (y := r)) H) ⟨⟨s, hs⟩, hF⟩
    filter_upwards [hω.eventually (eventually_ge_atTop (u i))] with k hk
    refine mem_iUnion.mpr ⟨i, ?_⟩
    change r ≤ N k (u i) ω
    unfold N
    rw [hEq, min_eq_left hk]
    exact (show r < F (d i) ω from hi).le.trans
      ((le_max_right _ _).trans (hmaj _ (d i).2))
  · intro k
    have hT : ∀ᵐ ω ∂P, 0 ≤ N k T ω := by
      filter_upwards [major, heq] with ω h hEq
      unfold N
      rw [hEq]
      exact (le_max_left _ _).trans (h (min T (τ k ω) : ℝ≥0)
        ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (min_le_left _ _)⟩)
    refine (maximal_countable (hN k) r T hT u (fun i => (d i).2.2)).trans_eq ?_
    have he := (hN k).setIntegral_eq (show (0 : ℝ≥0) ≤ T from bot_le) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at he
    rw [← he]
    calc
      _ = ∫ _ω, f₀ + C ∂P := by
        apply integral_congr_ae
        filter_upwards [init, heq] with ω h hEq
        simp [N, hEq, compensated, accumulated, h]
      _ = _ := by simp

end FlagAreas
