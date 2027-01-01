module

public import FlagAreas.Patching.Limits
public import FlagAreas.Geometry.Lift

/-! Discrete predictable selection and bounded gains on deterministic meshes. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Patching

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t T : ℝ} {u v : Ω → ℂ}

structure Step (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (s t : ℝ) (u : Ω → ℂ) : Prop where
  meas : Measurable[ℱ t.toNNReal] u
  int : Integrable u P
  mean : ∀ e : Set Ω, MeasurableSet[ℱ s.toNNReal] e → ∫ ω in e, u ω ∂P = 0

theorem Step.zero : Step P ℱ s t (fun _ => 0) :=
  ⟨measurable_const, integrable_zero _ _ _, fun _ _ => by simp⟩

theorem Step.select (hu : Step P ℱ s t u) (hv : Step P ℱ s t v)
    (hst : s ≤ t) {e : Set Ω} (he : MeasurableSet[ℱ s.toNNReal] e) [DecidablePred (· ∈ e)] :
    Step P ℱ s t (fun ω => if ω ∈ e then u ω else v ω) := by
  have he' : MeasurableSet e := ℱ.le _ _ he
  refine ⟨Measurable.ite (ℱ.mono (Real.toNNReal_mono hst) _ he) hu.meas hv.meas,
    Integrable.piecewise he'.nullMeasurableSet hu.int.restrict hv.int.restrict, ?_⟩
  intro d hd
  change ∫ ω in d, e.piecewise u v ω ∂P = 0
  rw [integral_piecewise he' hu.int.restrict.restrict hv.int.restrict.restrict, Measure.restrict_restrict he',
    Measure.restrict_restrict he'.compl, hu.mean _ (he.inter hd), hv.mean _ (he.compl.inter hd),
    add_zero]

def sample (T : ℝ) (N j : ℕ) := grid T N j

theorem sample_mono (ht : 0 ≤ T) (N j : ℕ) : sample T N j ≤ sample T N (j+1) := by
  unfold sample grid
  gcongr
  omega

abbrev Gain (Ω : Type*) := ℕ → ℕ → Ω → ℂ

structure Fair (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (T : ℝ) (g : Gain Ω) : Prop where
  step : ∀ N j, j < N → Step P ℱ (sample T N j) (sample T N (j+1)) (g N j)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂P, ∀ N j, j < N → ‖g N j ω‖ ≤ C
  small : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ∀ j, j < N → ‖g N j ω‖ ≤ 1

/-- After crossing the cap no further increments are taken. -/
def gain (C : ℝ) (g : Gain Ω) (N : ℕ) : ℕ → Ω → ℂ
  | 0 => fun _ => 0
  | j+1 => fun ω => gain C g N j ω +
      if ‖gain C g N j ω‖ ≤ C then g N j ω else 0

variable {g : Gain Ω} {C : ℝ}

theorem Fair.gain_mean (h : Fair P ℱ T g) (ht : 0 ≤ T) (C : ℝ) (N j : ℕ) (hj : j ≤ N) :
    Measurable[ℱ (sample T N j).toNNReal] (gain C g N j) ∧
    Integrable (gain C g N j) P ∧ ∫ ω, gain C g N j ω ∂P = 0 := by
  induction j with
  | zero => exact ⟨measurable_const, integrable_zero _ _ _, by simp [gain]⟩
  | succ j ih =>
    obtain ⟨hm, hi, he⟩ := ih (Nat.le_of_succ_le hj)
    let e := {ω | ‖gain C g N j ω‖ ≤ C}
    have hd : MeasurableSet[ℱ (sample T N j).toNNReal] e := by
      let _ := ℱ (sample T N j).toNNReal
      exact hm.norm (measurableSet_Iic (a := C))
    have H := (h.step N j hj).select Step.zero (sample_mono ht N j) hd
    have hm' := hm.mono (ℱ.mono (Real.toNNReal_mono (sample_mono ht N j))) le_rfl
    have h2 := H.meas
    refine ⟨?_, hi.add H.int, ?_⟩
    · let _ := ℱ (sample T N (j+1)).toNNReal
      exact hm'.add h2
    have h0 := H.mean univ MeasurableSet.univ
    rw [setIntegral_univ] at h0
    exact (integral_add hi H.int).trans (by rw [he, h0, add_zero])

omit m in
theorem gain_le {R : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ R) {ω : Ω} {N : ℕ}
    (h : ∀ j, j < N → ‖g N j ω‖ ≤ R) (j : ℕ) (hj : j ≤ N) :
    ‖gain C g N j ω‖ ≤ C + R := by
  induction j with
  | zero => simp [gain, add_nonneg hc hr]
  | succ j ih =>
    simp only [gain]
    split
    · exact (norm_add_le _ _).trans (add_le_add (by assumption) (h j hj))
    · rw [add_zero]; exact ih (Nat.le_of_succ_le hj)

omit m in
theorem gain_exact {Y : ℝ → Ω → ℂ} {ω : Ω} {N : ℕ} (ht : 0 ≤ T) (hN : 0 < N)
    (hy : Y 0 ω = 0) (hb : ∀ t ∈ Icc 0 T, ‖Y t ω‖ ≤ C)
    (h : ∀ j, j < N → g N j ω = Y (sample T N (j+1)) ω - Y (sample T N j) ω) :
    gain C g N N ω = Y T ω := by
  have he (j : ℕ) (hj : j ≤ N) : gain C g N j ω = Y (sample T N j) ω := by
    induction j with
    | zero => simp [sample, grid, gain, hy]
    | succ j ih =>
      simp only [gain]
      rw [ih (Nat.le_of_succ_le hj), ite_eq_left (hb (sample T N j) (grid_mem ht (Nat.le_of_succ_le hj))),
        h j hj, add_sub_cancel]
  rw [he _ le_rfl, show sample T N N = T by unfold sample grid; field_simp]

end FlagAreas.Patching
