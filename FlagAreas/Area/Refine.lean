module

public import FlagAreas.Area.Probability

/-! Compare two uniform partitions by passing to their common product grid.
The old integrand telescopes on each block of the finer partition. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Area

variable {S Ω : Type*} {T : ℝ} {a b : ℕ → ℕ}

theorem product_large (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    Tendsto (fun N => a N * b N) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ ha
  filter_upwards [hb.eventually (eventually_ge_atTop 1)] with N hN
  exact Nat.le_mul_of_pos_right _ hN

def productMesh (T : ℝ) (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) : Mesh T where
  size N := a N * b N
  time N := grid T (a N * b N)
  start _ := (Mesh.uniform T).start _
  mono ht _ := (Mesh.uniform T).mono ht _
  bound ht _ := (Mesh.uniform T).bound ht _
  finish := (product_large ha hb).eventually (Mesh.uniform T).finish
  fine ht ε hε := (product_large ha hb).eventually ((Mesh.uniform T).fine ht ε hε)

theorem block_time (T : ℝ) (a b k : ℕ) (hb : 0 < b) :
    grid T (a*b) (b*k) = grid T a k := by
  by_cases ha : a = 0
  · simp [ha, grid]
  unfold grid
  push_cast
  field_simp

def coarse (T : ℝ) (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    Tags (productMesh T ha hb) where
  time N j := grid T (a N * b N) (b N * (j / b N))
  before ht N j := ⟨(productMesh T ha hb).nonneg ht N _,
    (productMesh T ha hb).mono ht N (Nat.mul_div_le _ _)⟩
  fine ht ε hε := by
    filter_upwards [ha.eventually ((Mesh.uniform T).fine ht ε hε),
      hb.eventually (eventually_gt_atTop 0)] with N hN hB j hj
    have H := hN (j / b N) ((Nat.div_lt_iff_lt_mul hB).mpr hj)
    let M := productMesh T ha hb
    have hl := M.mono ht N (Nat.mul_div_le j (b N))
    have hr : j ≤ b N * (j / b N + 1) := by
      have := Nat.mod_lt j hB
      rw [Nat.mul_add, Nat.mul_one]
      have := Nat.div_add_mod j (b N)
      omega
    have hu := M.mono ht N hr
    change dist (grid T (a N * b N) (b N * (j / b N))) (grid T (a N * b N) j) < ε
    change grid T (a N * b N) j ≤ grid T (a N * b N) (b N * (j / b N + 1)) at hu
    rw [block_time _ _ _ _ hB] at hu
    change grid T (a N * b N) (b N * (j / b N)) ≤ grid T (a N * b N) j at hl
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hl), block_time _ _ _ _ hB]
    rw [Real.dist_eq] at H
    exact lt_of_le_of_lt ((sub_le_sub hu le_rfl).trans (le_abs_self _)) H

def difference (F : S → S → ℝ) (p : S × S) (x : S) : ℝ :=
  F p.2 x - F p.2 p.1 - F p.1 x

theorem block_sum (f : ℕ → ℝ) (a b : ℕ) :
    ∑ k ∈ Finset.range (a*b), f k =
      ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, f (b*i+j) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, Nat.mul_comm a b]

theorem block_difference (F : S → S → ℝ) (hz : ∀ x, F x x = 0)
    (U : ℝ → Ω → S) (T : ℝ) (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (N : ℕ) (hB : 0 < b N) (ω : Ω) :
    Tagged.meshSum (difference F) U (coarse T ha hb) N ω =
      meshSum F U (Mesh.uniform T) (a N) ω - meshSum F U (Mesh.uniform T) (a N * b N) ω := by
  let V (k : ℕ) := U (grid T (a N*b N) k) ω
  let W (k : ℕ) := U (grid T (a N) k) ω
  have he (k : ℕ) : V (b N*k) = W k := by simp [V,W,block_time _ _ _ _ hB]
  change ∑ k ∈ Finset.range (a N*b N),
    (F (V (b N*(k/b N))) (V (k+1)) - F (V (b N*(k/b N))) (V k) - F (V k) (V (k+1))) =
    ∑ i ∈ Finset.range (a N), F (W i) (W (i+1)) -
    ∑ k ∈ Finset.range (a N*b N), F (V k) (V (k+1))
  rw [Finset.sum_sub_distrib, block_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  trans ∑ j ∈ Finset.range (b N),
    (F (W i) (V (b N*i+(j+1))) - F (W i) (V (b N*i+j)))
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Nat.mul_add_div hB, Nat.div_eq_of_lt (Finset.mem_range.mp hj), add_zero, he, add_assoc]
  · rw [Finset.sum_range_sub (fun j => F (W i) (V (b N*i+j))), add_zero,
      ← Nat.mul_succ, he, he, hz, sub_zero]

variable [MetricSpace S] [CompactSpace S] [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → S}
    {F : S → S → ℝ} {G : S × S × Coeff → S → ℂ}

theorem close_refinement (h : Tagged.Controlled P ℱ U (difference F) G)
    (hz : ∀ x, F x x = 0) (hG : ∀ x c, G (x,x,c) x = 0)
    (ht : 0 ≤ T) (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    Close P (meshSum F U (Mesh.uniform T) ∘ a)
      (meshSum F U (Mesh.uniform T) ∘ (fun N => a N * b N)) := by
  intro ε hε
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun _ =>
    h.trans_le measureReal_nonneg, ?_⟩
  intro η hη
  have H := h.tail (coarse T ha hb) ht (le_refl 0) (by simp [hG]) hε
    (show 0*T < η * (min ε 1)^2 by rw [zero_mul]; positivity)
  filter_upwards [H, hb.eventually (eventually_gt_atTop 0)] with N hN hB
  simp only [block_difference F hz U T ha hb N hB] at hN
  exact hN

theorem stable_of_difference (h : Tagged.Controlled P ℱ U (difference F) G)
    (hz : ∀ x, F x x = 0) (hG : ∀ x c, G (x,x,c) x = 0)
    (ht : 0 ≤ T) : Stable P (meshSum F U (Mesh.uniform T)) := by
  intro a b ha hb
  refine (close_refinement h hz hG ht ha hb).trans ?_
  have H := (close_refinement h hz hG ht hb ha).symm
  simpa only [Nat.mul_comm] using H

end FlagAreas.Area
