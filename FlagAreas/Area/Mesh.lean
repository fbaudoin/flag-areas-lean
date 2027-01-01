module

public import FlagAreas.Area.Parameter

/-! Deterministic partitions of a fixed time interval with vanishing mesh.
Repeated points are allowed. The number of steps can depend arbitrarily on N. -/

open Filter Topology MeasureTheory Set Complex FlagAreas.Geometry FlagAreas.Patching

@[expose] public noncomputable section

namespace FlagAreas.Area

structure Mesh (T : ℝ) where
  size : ℕ → ℕ
  time : ℕ → ℕ → ℝ
  start : ∀ N, time N 0 = 0
  mono : 0 ≤ T → ∀ N, Monotone (time N)
  bound : 0 ≤ T → ∀ N, time N (size N) ≤ T
  finish : ∀ᶠ N in atTop, time N (size N) = T
  fine : 0 ≤ T → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N in atTop, ∀ k, k < size N → dist (time N (k+1)) (time N k) < ε

namespace Mesh

def uniform (T : ℝ) : Mesh T where
  size N := N
  time := grid T
  start N := by simp [grid]
  mono ht N := monotone_nat_of_le_succ (sample_mono ht N)
  bound ht N := (grid_mem ht (le_refl N)).2
  finish := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    unfold grid
    field_simp
  fine ht ε hε := by
    have H : Tendsto (fun N : ℕ => T / N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [H.eventually (gt_mem_nhds hε)] with N hN k _
    rwa [grid_dist ht]

variable {T : ℝ} (M : Mesh T)

theorem nonneg (ht : 0 ≤ T) (N k : ℕ) : 0 ≤ M.time N k :=
  (M.start N).symm.le.trans (M.mono ht N (Nat.zero_le k))

theorem step (ht : 0 ≤ T) (N k : ℕ) : M.time N k ≤ M.time N (k+1) :=
  M.mono ht N (Nat.le_succ k)

theorem mem (ht : 0 ≤ T) {N k : ℕ} (hk : k ≤ M.size N) : M.time N k ∈ Icc 0 T :=
  ⟨M.nonneg ht N k, (M.mono ht N hk).trans (M.bound ht N)⟩

theorem small {E : Type*} [PseudoMetricSpace E] {x : ℝ → E} (ht : 0 ≤ T)
    (hx : ContinuousOn x (Icc 0 T)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N in atTop, ∀ j, j < M.size N → ∀ u ∈ Icc (M.time N j) (M.time N (j+1)),
      dist (x u) (x (M.time N j)) < δ := by
  obtain ⟨ε, hε, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hx) δ hd
  filter_upwards [M.fine ht ε hε] with N hN j hj u h
  have h1 := M.mem ht hj.le
  have h2 := M.mem ht (Nat.succ_le_of_lt hj)
  apply hu _ ⟨h1.1.trans h.1, h.2.trans h2.2⟩ _ h1
  apply lt_of_le_of_lt _ (hN j hj)
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h.1)]
  exact (sub_le_sub h.2 le_rfl).trans (le_abs_self _)

def angle (z : ℝ → ℂ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (M.size N), (Complex.log (z (M.time N (k+1)) / z (M.time N k))).im

theorem angle_eventually {z L : ℝ → ℂ} (ht : 0 ≤ T)
    (hc : ContinuousOn L (Icc 0 T)) (he : ∀ s ∈ Icc 0 T, cexp (L s) = z s) :
    ∀ᶠ N in atTop, M.angle z N = (L T).im - (L 0).im := by
  filter_upwards [M.small ht hc Real.pi_pos, M.finish] with N h hN
  trans ∑ k ∈ Finset.range (M.size N), ((L (M.time N (k+1))).im - (L (M.time N k)).im)
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have h1 := M.mem ht (Nat.succ_le_of_lt hk')
    have h2 := M.mem ht hk'.le
    have hd' := h k hk' _ (right_mem_Icc.mpr (M.step ht N k))
    rw [dist_eq_norm] at hd'
    have hm := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hd')
    rw [← he _ h1, ← he _ h2, ← Complex.exp_sub, Complex.log_exp hm.1 hm.2.le, sub_im]
  · rw [Finset.sum_range_sub (fun k => (L (M.time N k)).im), hN, M.start]

end Mesh
end FlagAreas.Area
