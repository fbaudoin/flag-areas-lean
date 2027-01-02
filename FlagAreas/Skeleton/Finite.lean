module

public import FlagAreas.Skeleton.Grid

/-! Finite grid construction by inserting the largest time last. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Construction
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Skeleton

variable {S : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
variable {P : Measure (Raw ℝ S)} [IsProbabilityMeasure P] {K : ℝ → Kernel S S}
  [∀ t, IsMarkovKernel (K t)] {s t a b : ℝ} {H : Raw ℝ S → ℝ} {f : S → ℝ} {r : ℝ}


variable {D : Finset ℝ} {z : S}

theorem Grid.enlarge (h : Grid K z D P) (ht : 0 < t) (hd : ∀ i ∈ D, i < t)
    (ha : a ∈ insert (0:ℝ) D) (hm : ∀ i ∈ insert (0:ℝ) D, i ≤ a) :
    Grid K z (insert t D) (step P K a t) := by
  have H (i : ℝ) (hi : i ∈ insert (0:ℝ) D) : i < t := by
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ht
    · exact hd i hi
  constructor
  · intro g hg
    rw [step_integral P K a t (H := fun p => g (Raw.eval 0 p)) (by fun_prop),← h.start g hg]
    simp [append,ht]
  intro s hs b hb hsb f r hf G hG
  rcases hsb.eq_or_lt with rfl|hlt
  · rfl
  rw [Finset.insert_comm] at hs hb
  have hb' : b ≤ t := (Finset.mem_insert.mp hb).elim (fun e => e.le) (fun h => (H b h).le)
  have hs' := (Finset.mem_insert.mp hs).resolve_left (hlt.trans_le hb').ne
  rw [before P K a r hG hf.cont (H s hs') (H s hs')]
  rcases Finset.mem_insert.mp hb with rfl|hb
  · rw [next P hG hf (H s hs') (H a ha).le]
    exact h.property _ hs' _ ha (hm s hs') f r hf G hG
  rw [before P K a r hG hf.cont (H s hs') (H b hb)]
  exact h.property _ hs' _ hb hlt.le f r hf G hG

theorem finite (K : ℝ → Kernel S S) [∀ t, IsMarkovKernel (K t)] (z : S) (D : Finset ℝ)
    (hd : ∀ i ∈ D, 0 < i) : ∃ P : ProbabilityMeasure (Raw ℝ S), Grid K z D P := by
  induction D using Finset.induction_on_max with
  | empty =>
    refine ⟨⟨Measure.dirac (Raw.mk (fun _ => z)),inferInstance⟩,?_,?_⟩
    · intro g hg
      simp
    · intro s hs b hb
      simp at hs hb
      rw [hs,hb]
      exact fun _ _ _ _ _ _ => rfl
  | insert t D h ih =>
    obtain ⟨P,hP⟩ := ih (fun i hi => hd i (Finset.mem_insert_of_mem hi))
    have hn : (insert (0:ℝ) D).Nonempty := Finset.insert_nonempty _ _
    have H := hP.enlarge (hd t (Finset.mem_insert_self _ _)) h
      (Finset.max'_mem _ hn) (fun _ hi => Finset.le_max' _ _ hi)
    exact ⟨⟨_,inferInstance⟩,H⟩

end FlagAreas.Skeleton
