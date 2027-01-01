module

public import FlagAreas.Driver.Freeze

/-! Discrete exponential compensation on a time interval following a past event. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

def shifted (U : ℝ → Ω → Frame n) (s : ℝ) (x : Ω) (v : ℝ) := U (max (v+s) 0) x

omit m in
theorem shift_eval (hs : 0 ≤ s) (ht : 0 ≤ t) (U : ℝ → Ω → Frame n) (x : Ω) :
    shifted U s x t = U (t+s) x := by rw [shifted,max_eq_left (add_nonneg ht hs)]

theorem shift_cont (s : ℝ) (p : ContinuousFrame P ℱ U) :
    ∀ᵐ x ∂P, Continuous (shifted U s x) :=
  p.paths.mono fun _ h => h.comp_continuous (by fun_prop) (fun _ => le_max_right _ _)

theorem shift_meas (p : ContinuousFrame P ℱ U) (hs : 0 ≤ s) (ht : 0 ≤ T)
    (M : Mesh T) (N : ℕ) {i j : ℕ} (h : i ≤ j) :
    StronglyMeasurable[ℱ (M.time N j+s).toNNReal] (fun x => shifted U s x (M.time N i)) := by
  simp_rw [shift_eval hs (M.nonneg ht N i)]
  exact (frame_observed p _ (add_nonneg (M.nonneg ht N i) hs)).mono
    (ℱ.mono (Real.toNNReal_mono (add_le_add_left (M.mono ht N h) s)))

theorem partial_meas (p : ContinuousFrame P ℱ U) (hf : ContDiff ℝ 2 f)
    (hs : 0 ≤ s) (ht : 0 ≤ T) (M : Mesh T) (N j : ℕ) :
    Measurable[ℱ (M.time N j+s).toNNReal] (fun x =>
      partialSum (view f) (drift D f) (shifted U s x) M N j) := by
  have H := fun {i : ℕ} (h : i ≤ j) => shift_meas p hs ht M N h
  let _ := ℱ (M.time N j+s).toNNReal
  apply Finset.measurable_sum
  intro i hi
  have h := H (Finset.mem_range.mp hi).le
  have h' := H (i := i+1) (Finset.mem_range.mp hi)
  exact ((view_cont hf).comp_stronglyMeasurable (h.prodMk h')).measurable.sub
    ((Complex.measurable_im.comp
      ((drift_cont D hf).comp_stronglyMeasurable (h.prodMk h)).measurable).mul_const _)

theorem before_meas (p : ContinuousFrame P ℱ U) (hf : ContDiff ℝ 2 f)
    (hs : 0 ≤ s) (ht : 0 ≤ T) (M : Mesh T) (N j : ℕ) :
    Measurable[ℱ (M.time N j+s).toNNReal] (fun x =>
      before (view f) (drift D f) a (shifted U s x) M N j) := by
  have h := shift_meas p hs ht M N (le_refl j)
  have hc : Continuous wave := by unfold wave; fun_prop
  exact (hc.measurable.comp ((partial_meas (D := D) p hf hs ht M N j).sub
    ((Complex.measurable_im.comp
      ((drift_cont D hf).comp_stronglyMeasurable (h.prodMk h)).measurable).mul_const _))).const_mul _

variable [IsProbabilityMeasure P]

theorem discrete_mean (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (hf : ContDiff ℝ 2 f) (hz : ∀ V : Frame n, f (V,V) = 0)
    (hs : 0 ≤ s) (hA : MeasurableSet[ℱ s.toNNReal] A) (ha : 0 ≤ a)
    (ht : 0 ≤ T) (M : Mesh T) (N : ℕ) :
    let Z := fun x => A.indicator (fun y =>
      discrete (view f) (drift D f) a (shifted U s y) M N) x
    Integrable Z P ∧ ∫ x, Z x ∂P = 0 := by
  let c (j : ℕ) := A.indicator (fun x =>
    before (view f) (drift D f) a (shifted U s x) M N j)
  let Y (j : ℕ) (x : Ω) := c j x * centeredStep (view f) (drift D f)
    (shifted U s x) (M.time N j) (M.time N (j+1))
  have H (j : ℕ) (hj : j ∈ Finset.range (M.size N)) :
      Integrable (Y j) P ∧ ∫ x, Y j x ∂P = 0 := by
    have hc : Measurable[ℱ (M.time N j+s).toNNReal] (c j) :=
      (before_meas p hf hs ht M N j).indicator
        (ℱ.mono (Real.toNNReal_mono (le_add_of_nonneg_left (M.nonneg ht N j))) _ hA)
    have hb (x : Ω) : ‖c j x‖ ≤ 1 := by
      by_cases hx : x ∈ A
      · simp only [c,indicator_of_mem hx]
        exact before_bound ha ht (Finset.mem_range.mp hj)
      simp [c,hx]
    have K := frozen p hp hf hz (add_nonneg (M.nonneg ht N j) hs)
      (add_le_add_left (M.step ht N j) s) hc hb
    simp only [Y,centeredStep,shifted,max_eq_left (add_nonneg (M.nonneg ht N _) hs)]
    simp only [correction,← intervalIntegral.integral_comp_add_right] at K
    exact K
  have he : A.indicator (fun x => discrete (view f) (drift D f) a (shifted U s x) M N) =
      fun x => ∑ j ∈ Finset.range (M.size N), Y j x := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx,c,Y,discrete]
  dsimp only
  rw [he]
  have hi := fun j hj => (H j hj).1
  exact ⟨integrable_finsetSum _ hi,(integral_finsetSum _ hi).trans
    (Finset.sum_eq_zero fun j hj => (H j hj).2)⟩

end FlagAreas.Driver
