module

public import FlagAreas.Driver.Clip
public import FlagAreas.Stratonovich.Signs

/-! Masking selected blocks by replacing their coarse tag by the fine left endpoint. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Stratonovich

open Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable [IsProbabilityMeasure P]

def mask (q : Tags M) (b : ℕ → Signs) : Tags M where
  time N k := if b N k then q.time N k else M.time N k
  before ht N k := by
    split
    · exact q.before ht N k
    exact ⟨M.nonneg ht N k,le_rfl⟩
  fine ht ε he := by
    filter_upwards [q.fine ht ε he] with N hN k hk
    split
    · exact hN k hk
    rwa [dist_self]

def selected (M L : Mesh T) (ht : 0 ≤ T) (b : ℕ → Signs) :=
  mask (M.tags L ht) (fun N k => b N (k / L.size N))

def block (F : Frame n → Frame n → ℝ) (U : ℝ → Ω → Frame n) (M L : Mesh T)
    (N k : ℕ) (x : Ω) (i : ℕ) :=
  F (U (M.time N i) x) (U (M.time N (i+1)) x) -
    cellSum F U L (M.time N i) (M.time N (i+1)) k x

omit m in
theorem mask_eq (F : Frame n → Frame n → ℝ) (hz : ∀ V, F V V = 0)
    (U : ℝ → Ω → Frame n) (M L : Mesh T) (ht : 0 ≤ T) (b : ℕ → Signs)
    (hL : L.time N (L.size N) = T) (x : Ω) :
    Tagged.meshSum (difference F) U (selected M L ht b) N x =
      ∑ i ∈ Finset.range (M.size N), if b N i then block F U M L N N x i else 0 := by
  let V (k : ℕ) := U (M.joined L N k) x
  let W (k : ℕ) := U (M.time N k) x
  change ∑ k ∈ Finset.range (M.size N * L.size N),
    difference F (V k,U (if b N (k/L.size N) then M.time N (k/L.size N)
      else M.joined L N k) x) (V (k+1)) = _
  rw [block_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have E (j : ℕ) (hj : j ∈ Finset.range (L.size N)) :
      (L.size N*i+j)/L.size N = i := by
    have h := Finset.mem_range.mp hj
    rw [Nat.mul_add_div (lt_of_le_of_lt (Nat.zero_le j) h),Nat.div_eq_of_lt h,add_zero]
  split_ifs with h
  · trans ∑ j ∈ Finset.range (L.size N),
      (F (W i) (V (L.size N*i+(j+1))) - F (W i) (V (L.size N*i+j)) -
        F (V (L.size N*i+j)) (V (L.size N*i+(j+1))))
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [E j hj,ite_eq_left h,add_assoc]
      rfl
    have H (j : ℕ) (hj : j ≤ L.size N) :
        V (L.size N*i+j) = U (M.cell L N i j) x := by
      unfold V
      rw [M.joined_cell L ht hL hi' hj]
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun j => F (W i) (V (L.size N*i+j))),
      H _ le_rfl,H _ (Nat.zero_le _),M.cell_zero L ht,Mesh.cell,clip,hL,
      min_eq_left (M.mem ht (Nat.succ_le_of_lt hi')).2,max_eq_right (M.step ht N i)]
    unfold W block
    rw [hz,sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [H _ hj'.le,H _ (Nat.succ_le_of_lt hj')]
    rfl
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [E j hj,ite_eq_right h]
    simp [V,difference,hz]


theorem masked_limit (hf : ContDiff ℝ 2 f) (hz : ∀ V : Frame n, f (V,V) = 0)
    (p : ContinuousFrame P ℱ U) (problem : MatrixProblem D P ℱ U) (ht : 0 ≤ T)
    (M L : Mesh T) (b : ℕ → Signs) :
    TendstoInMeasure P (fun N x => ∑ i ∈ Finset.range (M.size N),
      if b N i then block (view f) U M L N N x i else 0) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε he
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun _ =>
    h.trans_le measureReal_nonneg, ?_⟩
  intro η hη
  have hc : CompactSpace (Frame n) := inferInstance
  have K := @Tagged.Controlled.tail (Frame n) Ω _ hc _ P _ ℱ U T _ _
    (mismatch_controlled hf hz p problem) _ (selected M L ht b) ht 0 le_rfl
    (by simp [mismatch_zero hz]) ε η he (show 0*T < η * (min ε 1)^2 by rw [zero_mul]; positivity)
  filter_upwards [K,L.finish] with N hN hL
  simpa only [mask_eq (view f) hz U M L ht b hL,sub_zero] using hN

theorem signed_limit (hf : ContDiff ℝ 2 f) (hz : ∀ V : Frame n, f (V,V) = 0)
    (p : ContinuousFrame P ℱ U) (problem : MatrixProblem D P ℱ U) (ht : 0 ≤ T)
    (M L : Mesh T) (b : ℕ → Signs) :
    TendstoInMeasure P (fun N x => signed (block (view f) U M L N N x) (M.size N) (b N))
      atTop (fun _ => 0) := by
  have h := masked_limit hf hz p problem ht M L
  have H := Driver.sub (h b) (h (fun N i => !(b N i)))
  simp only [sub_zero] at H
  apply H.congr_left
  intro N
  filter_upwards with x
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by cases hb : b N i <;> simp

end FlagAreas.Stratonovich
