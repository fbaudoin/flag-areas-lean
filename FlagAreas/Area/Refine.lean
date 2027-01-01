module

public import FlagAreas.Area.Probability

/-! Reindexing deterministic partitions and telescoping over blocks. -/

open Filter Topology MeasureTheory Set

@[expose] public noncomputable section

namespace FlagAreas.Area

variable {S : Type*} {T : ℝ}

def Mesh.reindex (A : Mesh T) {a : ℕ → ℕ} (h : Tendsto a atTop atTop) : Mesh T where
  size N := A.size (a N)
  time N := A.time (a N)
  start N := A.start (a N)
  mono ht N := A.mono ht (a N)
  bound ht N := A.bound ht (a N)
  finish := h.eventually A.finish
  fine ht ε hε := h.eventually (A.fine ht ε hε)

def difference (F : S → S → ℝ) (p : S × S) (x : S) : ℝ :=
  F p.2 x - F p.2 p.1 - F p.1 x

theorem block_sum (f : ℕ → ℝ) (a b : ℕ) :
    ∑ k ∈ Finset.range (a*b), f k =
      ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, f (b*i+j) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, Nat.mul_comm a b]

end FlagAreas.Area
