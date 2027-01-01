module

public import FlagAreas.Gaussian.After

/-! Propagation through the radial history from a later starting time. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching FlagAreas.Geometry FlagAreas.Endpoint
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t : ℝ} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}
    {Z W : ℝ → Ω → ℂ} {f g : Ω → ℂ} {u : Coord n} {b : ℝ} {k : Index n}
    {E : Set Ω} {S T : ℝ≥0}

omit m in
theorem history_mono (Y : ℝ → Ω → Coord n) (h : S ≤ T) : history Y S ≤ history Y T := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨J,hJ,f,hf,rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom
    ⟨J,fun _ hi => le_trans (hJ hi) h,f,hf,rfl⟩

variable [IsProbabilityMeasure P] (q : After P ℱ S Y Z u b) (p : After P ℱ S Y W u b)
  (hy : ∀ t, 0 ≤ t → ∀ᵐ x ∂P, Simplex (Y t x))
  (init : ∀ E, MeasurableSet[history Y S] E → Match P Y Z W u E S)

include q p

theorem After.propagate (h : Match P Y Z W u E s)
    (hs : S ≤ s) (he : MeasurableSet[ℱ s.toNNReal] E) (ht : s ≤ t) :
    Match P Y Z W u E t :=
  compare_after (fun l => q.moment_cont u E l (S.val_nonneg.trans hs))
    (fun l => p.moment_cont u E l (S.val_nonneg.trans hs))
    (fun _ hr => q.deriv hs he hr) (fun _ hr => p.deriv hs he hr) h ht

include hy init

theorem After.cylinder {J : Finset ℝ≥0} {f : ℝ≥0 → Set Ω} (hf : ∀ i ∈ J, f i ∈ slice Y i)
    (hST : S ≤ T) (hJ : J.sup id ≤ T) : Match P Y Z W u (⋂ i ∈ J, f i) T := by
  induction J using Finset.induction_on_max generalizing T with
  | empty =>
    refine q.propagate p (init _ ?_) (s := S) le_rfl ?_ (show (S:ℝ) ≤ T from hST)
    · simp
    · simp
  | insert t J hlt ih =>
    have hf' : ∀ i ∈ J, f i ∈ slice Y i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hle : J.sup id ≤ t := Finset.sup_le fun v hv => (hlt v hv).le
    rw [Finset.sup_insert,id_eq,sup_eq_left.mpr hle] at hJ
    rcases le_total t S with ht|ht
    · have hE : MeasurableSet[history Y S] (⋂ i ∈ insert t J, f i) := by
        apply MeasurableSpace.measurableSet_generateFrom
        exact ⟨_,fun i hi => (Finset.mem_insert.mp hi).elim
          (fun he => he ▸ ht) (fun h => (hlt i h).le.trans ht),f,hf,rfl⟩
      exact q.propagate p (init _ hE) le_rfl (by rw [Real.toNNReal_coe]; exact history_le q.radial _ _ hE) hST
    have hm : MeasurableSet[ℱ t] (⋂ i ∈ insert t J, f i) := by
      have H := seen q.radial hf
      rwa [Finset.sup_insert,id_eq,sup_eq_left.mpr hle] at H
    refine q.propagate p (s := t) ?_ ht (by rwa [Real.toNNReal_coe]) hJ
    obtain ⟨D,hd,eq⟩ := hf t (Finset.mem_insert_self _ _)
    rw [Finset.set_biInter_insert,← eq]
    exact (ih hf' ht hle).inter q.toPaths p.toPaths t.val_nonneg (hy _ t.val_nonneg) hd

theorem After.past (hST : S ≤ T) (hE : MeasurableSet[history Y T] E) :
    Match P Y Z W u E T := by
  have hall := q.propagate p (init univ MeasurableSet.univ) le_rfl
    MeasurableSet.univ (show (S:ℝ) ≤ T from hST)
  have hle := (history_le q.radial T).trans (ℱ.le T)
  refine MeasurableSpace.induction_on_inter (m := history Y T)
    (C := fun E _ => Match P Y Z W u E T) rfl
    (isPiSystem_piiUnionInter _ (slice_pi Y) _) ?_ ?_ ?_ ?_ E hE
  · intro k
    simp [momentOn]
  · rintro _ ⟨J,hJ,f,hf,rfl⟩
    exact q.cylinder p hy init hf hST (Finset.sup_le fun i hi => hJ hi)
  · intro A hm ih k
    have H := hall k
    have H' := ih k
    simp only [momentOn,setIntegral_univ] at H H' ⊢
    erw [setIntegral_compl (hle _ hm) (q.integrable u k T.val_nonneg),
      setIntegral_compl (hle _ hm) (p.integrable u k T.val_nonneg),H,H']
    rfl
  · intro f hd hm ih k
    unfold momentOn
    erw [integral_iUnion (fun i => hle _ (hm i)) hd (q.integrable u k T.val_nonneg).integrableOn,
      integral_iUnion (fun i => hle _ (hm i)) hd (p.integrable u k T.val_nonneg).integrableOn]
    exact tsum_congr fun i => ih i k

end FlagAreas.Gaussian
