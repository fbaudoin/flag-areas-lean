module

public import FlagAreas.Localization
public import Mathlib.Analysis.Complex.Basic

/-! A two-stage convergence lemma for bounded predictable gains.
At fixed cover size the gains can overshoot their cap by one increment.
The increment goes to zero pathwise as the mesh tends to zero. -/

open Filter Topology MeasureTheory

@[expose] public noncomputable section

namespace FlagAreas.Patching

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem upper_bound {u : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ n in atTop, |u n| ≤ C) :
    |limsup u atTop| ≤ C := by
  have hb : IsBoundedUnder (· ≤ ·) atTop u :=
    isBoundedUnder_of_eventually_le (h.mono fun _ hh => (abs_le.mp hh).2)
  have hl : IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨-C, h.mono fun _ hh => (abs_le.mp hh).1⟩
  refine abs_le.mpr ⟨le_limsup_of_le hb ?_, limsup_le_of_le hl.isCoboundedUnder_le
    (h.mono fun _ hh => (abs_le.mp hh).2)⟩
  intro b h'
  obtain ⟨i, hi, hi'⟩ := (h.and h').exists
  exact (abs_le.mp hi).1.trans hi'

private theorem mean_upper {f : ℕ → Ω → ℝ} (hm : ∀ n, Measurable (f n))
    (he : ∀ n, ∫ ω, f n ω ∂P = 0) {C : ℝ} (hb : ∀ᵐ ω ∂P, ∀ n, |f n ω| ≤ C) :
    0 ≤ ∫ ω, limsup (fun n => f n ω) atTop ∂P := by
  let L (ω : Ω) := limsup (fun n => f n ω) atTop
  have hmL : Measurable L := Measurable.limsup hm
  let g (n : ℕ) (ω : Ω) := max (f n ω) (L ω)
  have hmg (n : ℕ) : AEStronglyMeasurable (g n) P :=
    ((hm n).max hmL).aestronglyMeasurable
  have bound (n : ℕ) : ∀ᵐ ω ∂P, ‖g n ω‖ ≤ C := by
    filter_upwards [hb] with ω h
    simp only [g, Real.norm_eq_abs]
    rcases le_total (f n ω) (L ω) with hl | hl
    · rw [max_eq_right hl]
      exact upper_bound (Eventually.of_forall h)
    · rw [max_eq_left hl]; exact h n
  have lim : ∀ᵐ ω ∂P, Tendsto (fun n => g n ω) atTop (𝓝 (L ω)) := by
    filter_upwards [hb] with ω h
    refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
      ha.trans_le (le_max_right _ _), ?_⟩
    intro b hb'
    have hbu : IsBoundedUnder (· ≤ ·) atTop (fun n => f n ω) :=
      isBoundedUnder_of_eventually_le (Eventually.of_forall fun i => (abs_le.mp (h i)).2)
    exact (eventually_lt_of_limsup_lt hb' hbu).mono fun n hn => max_lt hn hb'
  apply ge_of_tendsto (tendsto_integral_of_dominated_convergence (fun _ => C) hmg
    (integrable_const _) bound lim)
  refine Eventually.of_forall fun n => ?_
  rw [← he n]
  exact integral_mono_ae ((integrable_const C).mono' (hm n).aestronglyMeasurable
      (hb.mono fun ω h => by simpa using h n))
    ((integrable_const C).mono' (hmg n) (bound n)) (ae_of_all _ fun _ => le_max_left _ _)

/-- No convergence at a fixed cover size is required. Only the eventual
bound must be uniform in the size of the cover. -/
theorem mean_nonneg {f : ℕ → ℕ → Ω → ℝ} (hm : ∀ k n, Measurable (f k n))
    (he : ∀ k n, ∫ ω, f k n ω ∂P = 0)
    (hb : ∀ k, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ n, |f k n ω| ≤ C)
    {C : ℝ} (hu : ∀ k, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |f k n ω| ≤ C)
    {Y : Ω → ℝ} (hy : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ᶠ n in atTop, f k n ω = Y ω) :
    Integrable Y P ∧ 0 ≤ ∫ ω, Y ω ∂P := by
  let L (k : ℕ) (ω : Ω) := limsup (fun n => f k n ω) atTop
  have hl (k : ℕ) : AEStronglyMeasurable (L k) P :=
    (Measurable.limsup (hm k)).aestronglyMeasurable
  have bound (k : ℕ) : ∀ᵐ ω ∂P, ‖L k ω‖ ≤ C :=
    (hu k).mono fun ω h => by rw [Real.norm_eq_abs]; exact upper_bound h
  have lim : ∀ᵐ ω ∂P, Tendsto (fun k => L k ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [hy] with ω h
    exact tendsto_const_nhds.congr' (h.mono fun k hk =>
      ((tendsto_const_nhds (x := Y ω)).congr' (hk.mono fun _ h' => h'.symm)).limsup_eq.symm)
  refine ⟨(integrable_const C).mono' (aestronglyMeasurable_of_tendsto_ae atTop hl lim) ?_,
    ge_of_tendsto (tendsto_integral_of_dominated_convergence (fun _ => C) hl
      (integrable_const _) bound lim) ?_⟩
  · filter_upwards [lim, ae_all_iff.mpr bound] with ω h h'
    exact le_of_tendsto h.norm (Eventually.of_forall h')
  · exact Eventually.of_forall fun k => mean_upper (hm k) (he k) (hb k).choose_spec


theorem mean_zero {f : ℕ → ℕ → Ω → ℂ} (hm : ∀ k n, Measurable (f k n))
    (hi : ∀ k n, Integrable (f k n) P) (he : ∀ k n, ∫ ω, f k n ω ∂P = 0)
    (hb : ∀ k, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ n, ‖f k n ω‖ ≤ C)
    {C : ℝ} (hu : ∀ k, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ‖f k n ω‖ ≤ C)
    {Y : Ω → ℂ} (hy : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ᶠ n in atTop, f k n ω = Y ω) :
    Integrable Y P ∧ ∫ ω, Y ω ∂P = 0 := by
  have hp (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) :
      Integrable (fun ω => L (Y ω)) P ∧ 0 ≤ ∫ ω, L (Y ω) ∂P := by
    refine mean_nonneg (f := fun k n ω => L (f k n ω))
      (fun k n => L.continuous.measurable.comp (hm k n)) ?_ ?_ (C := C) ?_ ?_
    · intro k n
      rw [L.integral_comp_comm (hi k n), he, map_zero]
    · intro k
      obtain ⟨c, h⟩ := hb k
      exact ⟨c, h.mono fun ω h' n => (hL _).trans (h' n)⟩
    · exact fun k => (hu k).mono fun ω h => h.mono fun n hn => (hL _).trans hn
    · exact hy.mono fun ω h => h.mono fun k hk => hk.mono fun n hn => congrArg L hn
  have hz (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) :
      Integrable (fun ω => L (Y ω)) P ∧ ∫ ω, L (Y ω) ∂P = 0 := by
    have H := (hp (-L) (by simpa using hL)).2
    change 0 ≤ ∫ ω, -L (Y ω) ∂P at H
    rw [integral_neg, neg_nonneg] at H
    exact ⟨(hp L hL).1, le_antisymm H (hp L hL).2⟩
  obtain ⟨hr, er⟩ := hz Complex.reCLM Complex.abs_re_le_norm
  obtain ⟨hi', ei⟩ := hz Complex.imCLM Complex.abs_im_le_norm
  have hint : Integrable Y P := by
    simpa [Pi.add_def, Complex.re_add_im] using hr.ofReal.add (hi'.ofReal.mul_const Complex.I)
  refine ⟨hint, Complex.ext ?_ ?_⟩
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint, er, Complex.zero_re]
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint, ei, Complex.zero_im]

end FlagAreas.Patching
