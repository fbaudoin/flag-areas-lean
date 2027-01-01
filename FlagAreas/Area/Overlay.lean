module

public import FlagAreas.Area.Refine

/-! A common refinement of two deterministic partitions. Each interval
of the first mesh receives the second mesh clipped to that interval.
Empty intersections contribute only repeated points. -/

open Filter Topology MeasureTheory Set
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Area

def clip (a b t : ℝ) := max a (min b t)

theorem clip_mem {a b : ℝ} (h : a ≤ b) (t : ℝ) : clip a b t ∈ Icc a b :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

namespace Mesh

variable {T : ℝ} (A B : Mesh T)

def cell (N i j : ℕ) := clip (A.time N i) (A.time N (i+1)) (B.time N j)

def joined (N k : ℕ) := A.cell B N (k / B.size N) (k % B.size N)

theorem cell_mem (ht : 0 ≤ T) (N i j : ℕ) :
    A.cell B N i j ∈ Icc (A.time N i) (A.time N (i+1)) :=
  clip_mem (A.step ht N i) _

theorem cell_zero (ht : 0 ≤ T) (N i : ℕ) : A.cell B N i 0 = A.time N i := by
  rw [cell, clip, B.start, min_eq_right (A.nonneg ht _ _), max_eq_left (A.nonneg ht _ _)]

theorem joined_mono (ht : 0 ≤ T) (N : ℕ) : Monotone (A.joined B N) := by
  intro k l h
  rcases (Nat.div_le_div_right (c := B.size N) h).eq_or_lt with he | hl
  · have hm : k % B.size N ≤ l % B.size N := by
      rw [Nat.mod_eq_sub_mul_div, Nat.mod_eq_sub_mul_div, he]
      exact Nat.sub_le_sub_right h _
    unfold joined cell clip
    rw [he]
    exact max_le_max le_rfl (min_le_min le_rfl (B.mono ht N hm))
  · exact (A.cell_mem B ht _ _ _).2.trans
      ((A.mono ht N (Nat.succ_le_of_lt hl)).trans (A.cell_mem B ht _ _ _).1)

theorem joined_block (ht : 0 ≤ T) (N i : ℕ) (hb : 0 < B.size N) :
    A.joined B N (B.size N*i) = A.time N i := by
  rw [joined, Nat.mul_div_cancel_left _ hb, Nat.mul_mod_right, cell_zero _ _ ht]

theorem joined_bound (ht : 0 ≤ T) (N k : ℕ) :
    A.joined B N (k+1) ≤ A.time N (k / B.size N + 1) := by
  by_cases h : B.size N ∣ k+1
  · have hb : 0 < B.size N := Nat.pos_of_dvd_of_pos h (by omega)
    rw [joined, Nat.succ_div, ite_eq_left h, Nat.mod_eq_zero_of_dvd h, cell_zero _ _ ht]
  · unfold joined
    rw [Nat.succ_div, ite_eq_right h, add_zero]
    exact (A.cell_mem B ht _ _ _).2

theorem joined_small (ht : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ k, k < A.size N * B.size N →
      dist (A.joined B N (k+1)) (A.time N (k / B.size N)) < ε := by
  filter_upwards [A.fine ht ε hε] with N hN k hk
  have hb : 0 < B.size N := Nat.pos_of_mul_pos_left (Nat.zero_le k |>.trans_lt hk)
  have he := hN _ ((Nat.div_lt_iff_lt_mul hb).mpr hk)
  have hl := (A.cell_mem B ht N (k / B.size N) (k % B.size N)).1
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hl.trans (A.joined_mono B ht N (Nat.le_succ k))))]
  rw [Real.dist_eq] at he
  exact ((sub_le_sub (A.joined_bound B ht N k) le_rfl).trans (le_abs_self _)).trans_lt he

def overlay (ht : 0 ≤ T) : Mesh T where
  size N := A.size N * B.size N
  time := A.joined B
  start N := by simp [joined, cell_zero _ _ ht, A.start]
  mono := A.joined_mono B
  bound _ N := by
    rcases Nat.eq_zero_or_pos (B.size N) with h | h
    · simpa [h, joined, cell_zero _ _ ht, A.start] using ht
    rw [Nat.mul_comm, joined_block _ _ ht _ _ h]
    exact A.bound ht N
  finish := by
    filter_upwards [A.finish,B.finish] with N hA hB
    rcases Nat.eq_zero_or_pos (B.size N) with h | h
    · rw [h, B.start] at hB
      simp [h, joined, cell_zero _ _ ht, A.start, hB]
    rw [Nat.mul_comm, joined_block _ _ ht _ _ h, hA]
  fine _ ε hε := by
    filter_upwards [A.joined_small B ht hε] with N hN k hk
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (A.joined_mono B ht N (Nat.le_succ k)))]
    have H := hN k hk
    rw [Real.dist_eq] at H
    exact ((sub_le_sub le_rfl (A.cell_mem B ht _ _ _).1).trans (le_abs_self _)).trans_lt H

def tags (ht : 0 ≤ T) : Tags (A.overlay B ht) where
  time N k := A.time N (k / B.size N)
  before _ N k := ⟨A.nonneg ht _ _, (A.cell_mem B ht _ _ _).1⟩
  fine _ ε hε := by
    filter_upwards [A.joined_small B ht hε] with N hN k hk
    change dist _ (A.joined B N k) < ε
    have hl : A.time N (k / B.size N) ≤ A.joined B N k := (A.cell_mem B ht _ _ _).1
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hl)]
    have H := hN k hk
    rw [Real.dist_eq] at H
    exact ((sub_le_sub (A.joined_mono B ht N (Nat.le_succ k)) le_rfl).trans (le_abs_self _)).trans_lt H


theorem joined_cell (ht : 0 ≤ T) {N i j : ℕ} (hB : B.time N (B.size N) = T)
    (hi : i < A.size N) (hj : j ≤ B.size N) :
    A.joined B N (B.size N*i+j) = A.cell B N i j := by
  rcases Nat.eq_zero_or_pos (B.size N) with h | h
  · have hj' : j = 0 := by omega
    rw [h, B.start] at hB
    have H := (A.mem ht hi.le)
    rw [hj', h, zero_mul, zero_add, cell_zero _ _ ht]
    simp only [joined, Nat.zero_div, Nat.zero_mod, cell_zero _ _ ht, A.start]
    exact le_antisymm H.1 (H.2.trans hB.ge)
  rcases hj.eq_or_lt with rfl | hj'
  · rw [← Nat.mul_succ, joined_block _ _ ht _ _ h, cell, clip, hB,
      min_eq_left (A.mem ht (Nat.succ_le_of_lt hi)).2, max_eq_right (A.step ht N i)]
  rw [joined, Nat.mul_add_div h, Nat.div_eq_of_lt hj', add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hj']

variable {S Ω : Type*}

theorem cell_sum (F : S → S → ℝ) (U : ℝ → Ω → S) (ht : 0 ≤ T)
    {N : ℕ} (hB : B.time N (B.size N) = T) (ω : Ω) :
    meshSum F U (A.overlay B ht) N ω =
      ∑ i ∈ Finset.range (A.size N), ∑ j ∈ Finset.range (B.size N),
        F (U (A.cell B N i j) ω) (U (A.cell B N i (j+1)) ω) := by
  change ∑ k ∈ Finset.range (A.size N * B.size N),
    F (U (A.joined B N k) ω) (U (A.joined B N (k+1)) ω) = _
  rw [block_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  rw [add_assoc, joined_cell _ _ ht hB hi' hj'.le,
    joined_cell _ _ ht hB hi' (Nat.succ_le_of_lt hj')]

theorem clip_swap (f : ℝ → ℝ → ℝ) (hz : ∀ t, f t t = 0) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) :
    f (clip a b c) (clip a b d) = f (clip c d a) (clip c d b) := by
  unfold clip
  rcases le_total b c with h | h
  · rw [min_eq_left h, min_eq_left (h.trans hcd), hz, min_eq_right (hab.trans (h.trans hcd)),
      min_eq_right (h.trans hcd), max_eq_left (hab.trans h), max_eq_left h, hz]
  rcases le_total d a with k | k
  · rw [min_eq_right (hcd.trans (k.trans hab)), min_eq_right (k.trans hab),
      max_eq_left (hcd.trans k), max_eq_left k, hz, min_eq_left k, min_eq_left (k.trans hab), hz]
  rw [min_eq_right h, max_eq_right (le_min hab k), min_eq_right k, max_eq_right (le_min hcd h),
    max_comm a c, min_comm b d]

theorem overlay_swap (F : S → S → ℝ) (hz : ∀ x, F x x = 0) (U : ℝ → Ω → S)
    (ht : 0 ≤ T) {N : ℕ} (hA : A.time N (A.size N) = T) (hB : B.time N (B.size N) = T)
    (ω : Ω) : meshSum F U (A.overlay B ht) N ω = meshSum F U (B.overlay A ht) N ω := by
  rw [cell_sum _ _ _ _ ht hB, cell_sum _ _ _ _ ht hA, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact clip_swap (fun s t => F (U s ω) (U t ω)) (fun _ => hz _) (A.step ht N i) (B.step ht N j)


theorem overlay_difference (F : S → S → ℝ) (hz : ∀ x, F x x = 0) (U : ℝ → Ω → S)
    (ht : 0 ≤ T) {N : ℕ} (hB : B.time N (B.size N) = T) (ω : Ω) :
    Tagged.meshSum (difference F) U (A.tags B ht) N ω =
      meshSum F U A N ω - meshSum F U (A.overlay B ht) N ω := by
  let V (k : ℕ) := U (A.joined B N k) ω
  let W (k : ℕ) := U (A.time N k) ω
  change ∑ k ∈ Finset.range (A.size N * B.size N),
    (F (W (k/B.size N)) (V (k+1)) - F (W (k/B.size N)) (V k) - F (V k) (V (k+1))) =
    ∑ i ∈ Finset.range (A.size N), F (W i) (W (i+1)) -
    ∑ k ∈ Finset.range (A.size N*B.size N), F (V k) (V (k+1))
  rw [Finset.sum_sub_distrib, block_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  trans ∑ j ∈ Finset.range (B.size N),
    (F (W i) (V (B.size N*i+(j+1))) - F (W i) (V (B.size N*i+j)))
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [Nat.mul_add_div (lt_of_le_of_lt (Nat.zero_le j) hj'),
      Nat.div_eq_of_lt hj', add_zero, add_assoc]
  · have H (j : ℕ) (hj : j ≤ B.size N) :
        V (B.size N*i+j) = U (A.cell B N i j) ω := by
      unfold V
      rw [joined_cell _ _ ht hB hi' hj]
    rw [Finset.sum_range_sub (fun j => F (W i) (V (B.size N*i+j))), H _ le_rfl, H _ (Nat.zero_le _),
      cell_zero _ _ ht, cell, clip, hB, min_eq_left (A.mem ht (Nat.succ_le_of_lt hi')).2,
      max_eq_right (A.step ht N i)]
    unfold W
    rw [hz, sub_zero]

end Mesh

variable {S Ω : Type*} {T : ℝ} [MetricSpace S] [CompactSpace S]
    [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → S} {F : S → S → ℝ} {G : S × S × Coeff → S → ℂ}

theorem close_overlay (h : Tagged.Controlled P ℱ U (difference F) G)
    (hz : ∀ x, F x x = 0) (hG : ∀ x c, G (x,x,c) x = 0)
    (ht : 0 ≤ T) (A B : Mesh T) :
    Close P (meshSum F U A) (meshSum F U (A.overlay B ht)) := by
  intro ε hε
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun _ =>
    h.trans_le measureReal_nonneg, ?_⟩
  intro η hη
  have H := h.tail (A.tags B ht) ht (le_refl 0) (by simp [hG]) hε
    (show 0*T < η * (min ε 1)^2 by rw [zero_mul]; positivity)
  filter_upwards [H, B.finish] with N hN hB
  simp only [Mesh.overlay_difference A B F hz U ht hB] at hN
  exact hN

theorem close_partitions (h : Tagged.Controlled P ℱ U (difference F) G)
    (hz : ∀ x, F x x = 0) (hG : ∀ x c, G (x,x,c) x = 0)
    (ht : 0 ≤ T) (A B : Mesh T) :
    Close P (meshSum F U A) (meshSum F U B) := by
  refine (close_overlay h hz hG ht A B).trans ?_
  intro ε hε
  refine ((close_overlay h hz hG ht B A).symm ε hε).congr' ?_
  filter_upwards [A.finish,B.finish] with N hA hB
  simp only [Mesh.overlay_swap A B F hz U ht hA hB]

theorem stable_of_difference (h : Tagged.Controlled P ℱ U (difference F) G)
    (hz : ∀ x, F x x = 0) (hG : ∀ x c, G (x,x,c) x = 0)
    (ht : 0 ≤ T) : Stable P (meshSum F U (Mesh.uniform T)) := by
  intro a b ha hb
  exact close_partitions h hz hG ht ((Mesh.uniform T).reindex ha) ((Mesh.uniform T).reindex hb)

end FlagAreas.Area
