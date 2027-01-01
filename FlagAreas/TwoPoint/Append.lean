module

public import FlagAreas.Area.Partitions
public import FlagAreas.Driver.Limit
public import FlagAreas.Normal.Restart

/-! Additivity of stochastic areas by concatenation of deterministic partitions. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Patching
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Area.Mesh

variable {s t : ℝ} (M : Mesh t)

def initial (s : ℝ) : Mesh s where
  size N := N+1
  time N := grid s (N+1)
  start N := by simp [grid]
  mono hs N := (uniform s).mono hs (N+1)
  bound hs N := (uniform s).bound hs (N+1)
  finish := (tendsto_add_atTop_nat 1).eventually (uniform s).finish
  fine hs ε he := (tendsto_add_atTop_nat 1).eventually ((uniform s).fine hs ε he)

def stamp (s : ℝ) (N k : ℕ) :=
  if k < N+1 then grid s (N+1) k else s + M.time N (k-(N+1))

theorem stamp_left (s : ℝ) (N k : ℕ) (hk : k ≤ N+1) :
    stamp M s N k = grid s (N+1) k := by
  rcases hk.eq_or_lt with rfl|h
  · simp [stamp,M.start,grid]
    field_simp
  simp [stamp,h]

theorem stamp_right (s : ℝ) (N k : ℕ) :
    stamp M s N (N+1+k) = s + M.time N k := by
  simp [stamp]; omega

def append (hs : 0 ≤ s) (ht : 0 ≤ t) : Mesh (s+t) where
  size N := N+1 + M.size N
  time := stamp M s
  start N := by simp [stamp,grid]
  mono _ N := by
    apply monotone_nat_of_le_succ
    intro k
    rcases lt_or_ge k (N+1) with hk|hk
    · rw [stamp_left _ _ _ _ hk.le,stamp_left _ _ _ _ hk]
      exact (uniform s).step hs _ _
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_assoc (N+1) j 1,stamp_right,stamp_right]
    exact add_le_add_right (M.step ht N j) s
  bound _ N := by rw [stamp_right];exact add_le_add_right (M.bound ht N) s
  finish := by
    filter_upwards [M.finish] with N hN
    rw [stamp_right,hN]
  fine _ ε he := by
    filter_upwards [(initial s).fine hs ε he,M.fine ht ε he] with N hl hr k hk
    rcases lt_or_ge k (N+1) with h|h
    · rw [stamp_left _ _ _ _ h,stamp_left _ _ _ _ h.le]
      exact hl k h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_assoc (N+1) j 1,stamp_right,stamp_right,dist_add_left]
    exact hr j (by omega)

end FlagAreas.Area.Mesh

namespace FlagAreas.Area

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {s t : ℝ} {r : Fin n} {Z : ℝ → Ω → Mat n} {A : ℝ → Ω → State n}

omit m in
theorem sum_append (hs : 0 ≤ s) (ht : 0 ≤ t) (M : Mesh t) (a : ℝ) (j : Fin n) (N : ℕ)
    (x : Ω) : partitionSum a r j Z (M.append hs ht) N x =
    partitionSum a r j Z (Mesh.initial s) N x +
    partitionSum a r j (fun v => Z (s+v)) M N x := by
  simp only [partitionSum,Mesh.append,Mesh.initial]
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have H := Finset.mem_range.mp hk
    rw [Mesh.stamp_left _ _ _ _ H.le,Mesh.stamp_left _ _ _ _ H]
  apply Finset.sum_congr rfl
  intro k _
  rw [add_assoc (N+1) k 1,Mesh.stamp_right,Mesh.stamp_right]

theorem AllSums.restart [IsFiniteMeasure P] (h : AllSums P r Z A) (hs : 0 ≤ s) :
    AllSums P r (fun v => Z (s+v)) (fun v x => A (s+v) x - A s x) := by
  intro t ht M a j
  have H := Driver.sub (h _ (add_nonneg hs ht) (M.append hs ht) a j)
    (h s hs (Mesh.initial s) a j)
  simp only [sum_append,add_sub_cancel_left] at H
  exact H

end FlagAreas.Area
