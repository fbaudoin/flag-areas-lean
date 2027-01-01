module

public import FlagAreas.Patching.Step

/-! Gluing local martingale increments by predictable selection. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Patching

variable {Ω E : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {T : ℝ} {Y : ℝ → Ω → ℂ} {X : ℝ → Ω → E}
    {S R : Set E} {g : Gain Ω}

def Matches (P : Measure Ω) (T : ℝ) (X : ℝ → Ω → E) (Y : ℝ → Ω → ℂ)
    (S : Set E) (g : Gain Ω) : Prop :=
  ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ∀ j, j < N → X (sample T N j) ω ∈ S →
    g N j ω = Y (sample T N (j+1)) ω - Y (sample T N j) ω

def Patch (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (T : ℝ) (X : ℝ → Ω → E)
    (Y : ℝ → Ω → ℂ) (S : Set E) : Prop :=
  ∃ g : Gain Ω, Fair P ℱ T g ∧ Matches P T X Y S g

theorem Patch.empty : Patch P ℱ T X Y ∅ := by
  refine ⟨fun _ _ _ => 0, ⟨fun _ _ _ => Step.zero, ⟨0, le_rfl, ?_⟩, ?_⟩, ?_⟩
  all_goals simp [Matches]

variable [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

def Observed (ℱ : Filtration ℝ≥0 m) (X : ℝ → Ω → E) :=
  ∀ t, 0 ≤ t → Measurable[ℱ t.toNNReal] (X t)

theorem Patch.union (ht : 0 ≤ T) (hx : Observed ℱ X) (hs : IsOpen S)
    (p : Patch P ℱ T X Y S) (q : Patch P ℱ T X Y R) : Patch P ℱ T X Y (S ∪ R) := by
  classical
  obtain ⟨g, hg, mg⟩ := p
  obtain ⟨f, hf, mf⟩ := q
  let e (N j : ℕ) := {ω | X (sample T N j) ω ∈ S}
  refine ⟨fun N j ω => if ω ∈ e N j then g N j ω else f N j ω, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro N j hj
    have H := hx (sample T N j) (grid_mem ht hj.le).1
    exact (hg.step N j hj).select (hf.step N j hj) (sample_mono ht N j)
      (H hs.measurableSet)
  · obtain ⟨C, hc, h⟩ := hg.bound
    obtain ⟨D, _, h'⟩ := hf.bound
    refine ⟨max C D, hc.trans (le_max_left _ _), ?_⟩
    filter_upwards [h, h'] with ω hω hω'
    intro N j hj
    split
    · exact (hω N j hj).trans (le_max_left _ _)
    · exact (hω' N j hj).trans (le_max_right _ _)
  · filter_upwards [hg.small, hf.small] with ω h h'
    filter_upwards [h, h'] with N hN hN'
    intro j hj
    split
    · exact hN j hj
    · exact hN' j hj
  · filter_upwards [mg, mf] with ω h h'
    filter_upwards [h, h'] with N hN hN'
    intro j hj hm
    split
    next he => exact hN j hj he
    next he => exact hN' j hj (hm.resolve_left he)

theorem Patch.finite {ι : Type*} (ht : 0 ≤ T) (hx : Observed ℱ X)
    (s : ι → Set E) (ho : ∀ i, IsOpen (s i)) (hp : ∀ i, Patch P ℱ T X Y (s i))
    (I : Finset ι) : Patch P ℱ T X Y (⋃ i ∈ I, s i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (Patch.empty (P := P) (ℱ := ℱ) (T := T) (X := X) (Y := Y))
  | @insert i I _ ih =>
    rw [Finset.set_biUnion_insert]
    exact Patch.union ht hx (ho i) (hp i) ih


variable [IsProbabilityMeasure P]

theorem patch_mean (ht : 0 ≤ T) (hx : Observed ℱ X)
    (s : ℕ → Set E) (ho : ∀ i, IsOpen (s i)) (hp : ∀ i, Patch P ℱ T X Y (s i))
    (hpath : ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, X t ω ∈ ⋃ i, s i)
    {C : ℝ} (hc : 0 ≤ C) (hy : ∀ᵐ ω ∂P, Y 0 ω = 0 ∧ ∀ t ∈ Icc 0 T, ‖Y t ω‖ ≤ C) :
    Integrable (Y T) P ∧ ∫ ω, Y T ω ∂P = 0 := by
  choose g hf hm using fun k => Patch.finite ht hx s ho hp (Finset.range k)
  have fair (k N : ℕ) := (hf k).gain_mean ht C N N le_rfl
  refine mean_zero (f := fun k N => gain C (g k) N N)
    (fun k N => (fair k N).1.mono (ℱ.le _) le_rfl)
    (fun k N => (fair k N).2.1) (fun k N => (fair k N).2.2) ?_ (C := C + 1) ?_ ?_
  · intro k
    obtain ⟨R, hr, h⟩ := (hf k).bound
    exact ⟨C + R, h.mono fun ω hω N => gain_le hc hr (hω N) _ le_rfl⟩
  · intro k
    exact (hf k).small.mono fun ω h => h.mono fun N hN => gain_le hc zero_le_one hN _ le_rfl
  · filter_upwards [hpath, hy, ae_all_iff.mpr hm] with ω hp' hy' he
    obtain ⟨I, hI⟩ := (isCompact_Icc.image_of_continuousOn hp'.1).elim_finite_subcover
      s ho (image_subset_iff.mpr hp'.2)
    filter_upwards [eventually_gt_atTop (I.sup id)] with k hk
    filter_upwards [he k, eventually_gt_atTop 0] with N hN hpos
    refine gain_exact ht hpos hy'.1 hy'.2 fun j hj => hN j hj ?_
    obtain ⟨i, hi, hmem⟩ := mem_iUnion₂.mp (hI (mem_image_of_mem _ (grid_mem ht hj.le)))
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr
      (lt_of_le_of_lt (Finset.le_sup (f := id) hi) hk), hmem⟩

theorem local_mean [SecondCountableTopology E] (ht : 0 ≤ T) (hx : Observed ℱ X)
    (good : Set E)
    (patch : ∀ x ∈ good, ∃ s : Set E, IsOpen s ∧ x ∈ s ∧ Patch P ℱ T X Y s)
    (hpath : ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, X t ω ∈ good)
    {C : ℝ} (hc : 0 ≤ C) (hy : ∀ᵐ ω ∂P, Y 0 ω = 0 ∧ ∀ t ∈ Icc 0 T, ‖Y t ω‖ ≤ C) :
    Integrable (Y T) P ∧ ∫ ω, Y T ω ∂P = 0 := by
  classical
  choose s ho hmem hp using fun x : good => patch x x.2
  obtain ⟨I, hI, he⟩ := TopologicalSpace.isOpen_iUnion_countable s ho
  have H (x : E) (hx : x ∈ good) : x ∈ ⋃ i ∈ I, s i := by
    rw [he]
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨ω, _, hω⟩ := hpath.exists
  obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (H _ (hω 0 ⟨le_rfl, ht⟩))
  obtain ⟨u, hu⟩ := hI.exists_eq_range ⟨i, hi⟩
  refine patch_mean ht hx (fun i => s (u i)) (fun i => ho _) (fun i => hp _) ?_ hc hy
  filter_upwards [hpath] with ω h
  refine ⟨h.1, fun t ht' => ?_⟩
  obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.mp (H _ (h.2 t ht'))
  rw [hu] at hj
  obtain ⟨k, rfl⟩ := hj
  exact mem_iUnion.mpr ⟨k, hj'⟩

end FlagAreas.Patching
