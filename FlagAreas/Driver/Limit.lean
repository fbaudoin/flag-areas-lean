module

public import FlagAreas.Driver.Fourier

/-! Adapted limits of smooth two-point sums and elementary probability estimates. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {V W : ℕ → Ω → ℝ} {Y Z : Ω → ℝ} [IsFiniteMeasure P]

theorem near (h : Close P V W) (k : TendstoInMeasure P W atTop Y) :
    TendstoInMeasure P V atTop Y := by
  rw [tendstoInMeasure_iff_measureReal_norm] at k ⊢
  exact h.trans k

theorem sub (h : TendstoInMeasure P V atTop Y) (k : TendstoInMeasure P W atTop Z) :
    TendstoInMeasure P (fun i x => V i x - W i x) atTop (fun x => Y x - Z x) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at h k ⊢
  apply Close.trans (Y := fun i x => Y x - W i x)
  · intro ε he
    simpa only [sub_sub_sub_cancel_right] using h ε he
  intro ε he
  simpa only [sub_sub_sub_cancel_left,norm_sub_rev (Z _) (W _ _)] using k ε he

theorem add (h : TendstoInMeasure P V atTop Y) (k : TendstoInMeasure P W atTop Z) :
    TendstoInMeasure P (fun i x => V i x + W i x) atTop (fun x => Y x + Z x) := by
  have H := sub (V := fun _ _ => 0) (Y := fun _ => 0)
    (by simp [tendstoInMeasure_iff_measureReal_norm]; intro ε he; simp [he.not_ge]) k
  simpa only [zero_sub,sub_neg_eq_add] using sub h H

theorem mul (h : TendstoInMeasure P V atTop Y) (Z : Ω → ℝ) {C : ℝ} (hc : 0 < C)
    (hb : ∀ x, ‖Z x‖ ≤ C) :
    TendstoInMeasure P (fun i x => Z x * V i x) atTop (fun x => Z x * Y x) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at h ⊢
  intro ε he
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun i => measureReal_mono ?_)
    (h (ε/C) (by positivity))
  intro x hx
  change ε ≤ ‖Z x * V i x - Z x * Y x‖ at hx
  rw [← mul_sub,norm_mul] at hx
  exact (div_le_iff₀' hc).mpr (hx.trans (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)))

theorem sum {ι : Type*} (I : Finset ι) {V : ι → ℕ → Ω → ℝ} {Y : ι → Ω → ℝ}
    (h : ∀ i ∈ I, TendstoInMeasure P (V i) atTop (Y i)) :
    TendstoInMeasure P (fun N x => ∑ i ∈ I, V i N x) atTop (fun x => ∑ i ∈ I, Y i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [tendstoInMeasure_iff_measureReal_norm]; intro ε he; simp [he.not_ge]
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

def Integral (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (U : ℝ → Ω → Frame n)
    (f : Mat n × Mat n → ℝ) (B : ℝ → Ω → ℝ) : Prop :=
  (∀ t, 0 ≤ t → Measurable[ℱ t.toNNReal] (B t)) ∧
  ∀ t, 0 ≤ t → ∀ M : Mesh t, TendstoInMeasure P (meshSum (view f) U M) atTop (B t)

omit [IsFiniteMeasure P] in
theorem integral_exists [IsProbabilityMeasure P] (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem D P ℱ U) (hf : ContDiff ℝ 2 f) (hz : ∀ V : Frame n, f (V,V) = 0) :
    ∃ B, Integral P ℱ U f B := by
  have H (t : ℝ) : ∃ b : Ω → ℝ, 0 ≤ t → Measurable[ℱ t.toNNReal] b ∧
      ∀ M : Mesh t, TendstoInMeasure P (meshSum (view f) U M) atTop b := by
    by_cases ht : 0 ≤ t
    · let M := Mesh.uniform t
      obtain ⟨b,hb⟩ := (matrix_stable hf hz p hp ht).exists_limit
        (meshSum_measurable p M ht hf.continuous)
      obtain ⟨k,_,hk⟩ := hb.exists_seq_tendsto_ae
      let g (i : ℕ) := meshSum (view f) U M (k i)
      refine ⟨fun x => limsup (fun i => g i x) atTop,fun _ => ⟨?_,fun L => ?_⟩⟩
      · apply Measurable.limsup
        intro i
        have h (j : ℕ) (hj : j ≤ M.size (k i)) :
            StronglyMeasurable[ℱ t.toNNReal] (U (M.time (k i) j)) :=
          (frame_observed p _ (M.nonneg ht _ _)).mono (ℱ.mono (Real.toNNReal_mono (M.mem ht hj).2))
        let _ := ℱ t.toNNReal
        exact Finset.measurable_fun_sum _ fun j hj =>
          ((view_cont hf).comp_stronglyMeasurable ((h j (Finset.mem_range.mp hj).le).prodMk
            (h (j+1) (Finset.mem_range.mp hj)))).measurable
      exact near (matrix_close hf hz p hp ht L M) (hb.congr_right (hk.mono fun _ h => h.limsup_eq.symm))
    exact ⟨0,fun h => (ht h).elim⟩
  choose B hB using H
  exact ⟨B,fun t ht => (hB t ht).1,fun t ht => (hB t ht).2⟩

end FlagAreas.Driver
