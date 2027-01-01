module

public import FlagAreas.Lamperti.Fair

/-! Discrete approximations from above to a pair of stopping times. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry FlagAreas.Clock
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Lamperti

open FlagAreas.Euclidean
open scoped ComplexConjugate

variable {n : ℕ} {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {B : ℝ≥0 → Γ → ℝ}
    {r t s a : ℝ} {z : Row n} {G : Ω → Pinned.Path n}

variable {T : ℝ} {M : ℝ → Ω → ℂ} {ℱ : Filtration ℝ≥0 m}
    {U V : Ω → ℝ} {A : Set Ω} {N j : ℕ}

def roundUp (T : ℝ) (N : ℕ) (u : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => if grid T N j < u then grid T N (j+1) else roundUp T N u j

theorem grid_next (T : ℝ) (N j : ℕ) : grid T N (j+1) = grid T N j + T / N := by
  simp [grid,add_mul]

theorem round_bounds (ht : 0 ≤ T) {u : ℝ} (hu : 0 ≤ u) (N j : ℕ) :
    min (grid T N j) u ≤ roundUp T N u j ∧
      roundUp T N u j ≤ grid T N j ∧ roundUp T N u j ≤ u + T / N := by
  induction j with
  | zero => simp [grid,roundUp,hu]; positivity
  | succ j ih =>
    rw [roundUp]
    have hn : 0 ≤ T / (N:ℝ) := by positivity
    split
    · rename_i h
      rw [grid_next]
      exact ⟨min_le_left _ _,le_rfl,by linarith⟩
    rename_i h
    have H := le_of_not_gt h
    rw [min_eq_right H] at ih
    rw [grid_next]
    exact ⟨(min_le_right _ _).trans ih.1,by linarith [ih.2.1],ih.2.2⟩

theorem round_mem (ht : 0 ≤ T) {u : ℝ} (hu : 0 ≤ u) (N : ℕ) :
    roundUp T N u N ∈ Icc 0 T := by
  have H := round_bounds ht hu N N
  have hg := grid_mem ht (le_refl N)
  exact ⟨(le_min hg.1 hu).trans H.1,H.2.1.trans hg.2⟩

theorem round_limit (ht : 0 ≤ T) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun N => roundUp T N u N) atTop (𝓝 (min T u)) := by
  have h : Tendsto (fun N : ℕ => min T u + T / N) atTop (𝓝 (min T u)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat T).const_add (min T u)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have he : grid T N N = T := by unfold grid;field_simp
    simpa only [he] using (round_bounds ht hu N N).1
  filter_upwards with N
  rw [← min_add_add_right]
  exact le_min ((round_mem ht hu N).2.trans (le_add_of_nonneg_right (by positivity)))
    (round_bounds ht hu N N).2.2

omit m in
theorem round_step (ht : 0 ≤ T) {u : ℝ} (hu : 0 ≤ u) (M : ℝ → Ω → ℂ) (w : Ω) (N j : ℕ) :
    M (roundUp T N u (j+1)) w - M (roundUp T N u j) w =
      if grid T N j < u then M (grid T N (j+1)) w - M (grid T N j) w else 0 := by
  rw [roundUp]
  split
  · rename_i h
    have H := round_bounds ht hu N j
    rw [min_eq_left h.le] at H
    rw [le_antisymm H.2.1 H.1]
  exact sub_self _

end FlagAreas.Lamperti
