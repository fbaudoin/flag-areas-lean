module

public import FlagAreas.Driver.Limit

/-! Sums on deterministic subintervals via concatenation with a uniform prefix. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

def point (s : ℝ) (M : Mesh T) (N k : ℕ) :=
  if k < N+1 then grid s (N+1) k else M.time N (k-(N+1)) + s

theorem point_left (s : ℝ) (M : Mesh T) {N k : ℕ} (h : k ≤ N+1) :
    point s M N k = grid s (N+1) k := by
  rcases h.eq_or_lt with rfl|h
  · simp [point,grid,M.start]
    field_simp
  exact ite_eq_left h

theorem point_right (s : ℝ) (M : Mesh T) (N k : ℕ) :
    point s M N (N+1+k) = M.time N k + s := by simp [point]; omega

def prepend (hs : 0 ≤ s) (ht : 0 ≤ T) (M : Mesh T) : Mesh (T+s) where
  size N := N+1 + M.size N
  time := point s M
  start N := by simp [point,grid]
  mono _ N := by
    apply monotone_nat_of_le_succ
    intro k
    by_cases h : k < N+1
    · rw [point_left s M h.le,point_left s M (Nat.succ_le_of_lt h)]
      exact (Mesh.uniform s).step hs (N+1) k
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [point_right,add_assoc,point_right]
    exact add_le_add_left (M.step ht N j) s
  bound _ N := by rw [point_right];exact add_le_add_left (M.bound ht N) s
  finish := M.finish.mono fun N h => by rw [point_right,h]
  fine _ ε he := by
    have H := ((Mesh.uniform s).fine hs ε he).filter_mono (le_refl _)
    have hN : Tendsto (fun N : ℕ => N+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
    filter_upwards [hN.eventually H,M.fine ht ε he] with N h₁ h₂ k hk
    by_cases h : k < N+1
    · rw [point_left s M h.le,point_left s M (Nat.succ_le_of_lt h)]
      exact h₁ k h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [point_right,add_assoc,point_right,dist_add_right]
    exact h₂ j (by omega)

omit m in
theorem split_sum (hs : 0 ≤ s) (ht : 0 ≤ T) (M : Mesh T) (F : Frame n → Frame n → ℝ)
    (U : ℝ → Ω → Frame n) (N : ℕ) (x : Ω) :
    meshSum F U (prepend hs ht M) N x =
      meshSum F U (Mesh.uniform s) (N+1) x +
      meshSum F (fun t x => shifted U s x t) M N x := by
  unfold meshSum increments
  simp only [prepend]
  rw [Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have h := Finset.mem_range.mp hj
    rw [point_left s M h.le,point_left s M (Nat.succ_le_of_lt h)]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [point_right,add_assoc,point_right,shift_eval hs (M.nonneg ht N j),
      shift_eval hs (M.nonneg ht N (j+1))]

variable {B : ℝ → Ω → ℝ} [IsFiniteMeasure P]

theorem Integral.interval (h : Integral P ℱ U f B) (hs : 0 ≤ s) (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (meshSum (view f) (fun t x => shifted U s x t) M) atTop
      (fun x => B (T+s) x - B s x) := by
  have hN : Tendsto (fun N : ℕ => N+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  apply (sub (h.2 _ (add_nonneg ht hs) (prepend hs ht M))
    ((h.2 _ hs (Mesh.uniform s)).comp hN)).congr_left
  intro N
  filter_upwards with x
  simp only [Function.comp_apply,split_sum,add_sub_cancel_left]

end FlagAreas.Driver
