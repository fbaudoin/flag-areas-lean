module

public import FlagAreas.Area.Stop

/-! A criterion for sums of two-point errors to vanish in probability. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Patching
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Area

variable {S Ω : Type*} [MetricSpace S] [CompactSpace S] [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
    {U : ℝ → Ω → S} {T : ℝ} {F : S → S → ℝ} {G : S × Coeff → S → ℂ}

def squareTest (F : S → S → ℝ) (p : S × Coeff) (x : S) : ℂ :=
  ↑(stepSquare p.2 (F p.1 x))

def controls (F : S → S → ℝ) (U : ℝ → Ω → S) {T : ℝ} (M : Mesh T) (N j : ℕ) (ω : Ω) : Coeff :=
  coeff (stopped F U M N j ω)

structure Flat (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (U : ℝ → Ω → S)
    (F : S → S → ℝ) (G : S × Coeff → S → ℂ) : Prop where
  observed : ∀ t, 0 ≤ t → StronglyMeasurable[ℱ t.toNNReal] (U t)
  paths : ∀ᵐ ω ∂P, ContinuousOn (fun s => U s ω) (Ici 0)
  obs : Continuous (Function.uncurry F)
  drift : Continuous (Function.uncurry G)
  diagonal : ∀ x, F x x = 0
  zero : ∀ x c, G (x,c) x = 0
  test : ∀ p, LocalTest P ℱ (fun t ω => squareTest F p (U t ω)) (fun t ω => G p (U t ω))

theorem Flat.stopped_mean (h : Flat P ℱ U F G) (M : Mesh T) (ht : 0 ≤ T) (N : ℕ) :
    let Y := fun ω => (↑((stopped F U M N (M.size N) ω)^2) : ℂ) -
      remainder G U M (controls F U M) N ω
    Integrable Y P ∧ ∫ ω, Y ω ∂P = 0 := by
  let R (j : ℕ) (ω : Ω) := correction G U (M.time N j) (M.time N (j+1))
    (U (M.time N j) ω, controls F U M N j ω) ω
  let Z (j : ℕ) (ω : Ω) :=
    (↑(stepSquare (controls F U M N j ω) (increments F U M N ω j)) : ℂ) - R j ω
  have H (j : ℕ) : Integrable (Z j) P ∧ ∫ ω, Z j ω ∂P = 0 := by
    have hs : 0 ≤ M.time N j := M.nonneg ht _ _
    have hc : Continuous (Function.uncurry (squareTest F)) := by
      have hh := h.obs.comp (show Continuous (fun p : (S × Coeff) × S => (p.1.1,p.2))
        by fun_prop)
      simp only [Function.comp_def, Function.uncurry] at hh
      unfold Function.uncurry squareTest stepSquare
      exact Complex.continuous_ofReal.comp (((continuous_const.mul
        (continuous_subtypeVal.comp continuous_fst.snd.fst)).mul hh).add
          ((continuous_subtypeVal.comp continuous_fst.snd.snd).mul (hh.pow 2)))
    have hu : StronglyMeasurable[ℱ (M.time N j).toNNReal]
        (fun ω => (U (M.time N j) ω, controls F U M N j ω)) := by
      have hm := stopped_measurable M ht h.observed h.obs N j
      have he := h.observed _ hs
      let _ := ℱ (M.time N j).toNNReal
      exact he.prodMk (coeff_measurable.comp hm).stronglyMeasurable
    have he := freeze_test hc h.drift h.test h.paths hs (M.step ht N j) hu
    simpa only [squareTest, h.diagonal, show ∀ c, stepSquare c 0 = 0 by simp [stepSquare],
      Complex.ofReal_zero, sub_zero, Z, increments, R] using he
  have e (ω : Ω) : (↑((stopped F U M N (M.size N) ω)^2) : ℂ) -
      remainder G U M (controls F U M) N ω = ∑ j ∈ Finset.range (M.size N), Z j ω := by
    simp only [Z, controls, stopped, R, remainder, Finset.sum_sub_distrib,
      ← Complex.ofReal_sum, stop_square]
  dsimp only
  simp_rw [e]
  refine ⟨integrable_finsetSum _ (fun j _ => (H j).1), ?_⟩
  rw [integral_finsetSum _ (fun j _ => (H j).1)]
  exact Finset.sum_eq_zero fun j _ => (H j).2

theorem Flat.integrable (h : Flat P ℱ U F G) (M : Mesh T) (ht : 0 ≤ T) (N : ℕ) :
    Integrable (fun ω => (stopped F U M N (M.size N) ω)^2) P := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.obs.continuousOn
  have hm := (stopped_measurable M ht h.observed h.obs N (M.size N)).mono (ℱ.le _) le_rfl
  refine (integrable_const ((1 + max C 0)^2)).mono' (hm.pow_const 2).aestronglyMeasurable ?_
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (stop_bound _ (le_max_right C 0)
    (fun j => (hC (U (M.time N j) ω, U (M.time N (j+1)) ω) trivial).trans
      (le_max_left _ _)) _) _


theorem Flat.second_moment (h : Flat P ℱ U F G) (M : Mesh T) (ht : 0 ≤ T) :
    Tendsto (fun N => ∫ ω, (stopped F U M N (M.size N) ω)^2 ∂P) atTop (𝓝 0) := by
  let R := remainder G U M (controls F U M)
  have hw (N : ℕ) : Integrable (fun ω => (↑((stopped F U M N (M.size N) ω)^2) : ℂ)) P :=
    (h.integrable M ht N).ofReal
  have hi (N : ℕ) : Integrable (R N) P := by
    refine ((hw N).sub (h.stopped_mean M ht N).1).congr (ae_of_all _ fun ω => ?_)
    change (↑((stopped F U M N (M.size N) ω)^2) : ℂ) - (↑((stopped F U M N (M.size N) ω)^2) - R N ω) = R N ω
    abel
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.drift.continuousOn
  have hb (N : ℕ) : ∀ᵐ ω ∂P, ‖R N ω‖ ≤ max C 0 * T :=
    ae_of_all _ fun ω => remainder_bound M ht _ _ _ (le_max_right C 0)
      (fun j _ t _ => (hC (_,_) trivial).trans (le_max_left _ _))
  have hl : ∀ᵐ ω ∂P, Tendsto (fun N => R N ω) atTop (𝓝 0) :=
    h.paths.mono fun ω hω => remainder_zero M ht h.drift h.zero _ ω (hω.mono Icc_subset_Ici_self)
  have H := tendsto_integral_of_dominated_convergence (fun _ => max C 0 * T)
    (fun N => (hi N).aestronglyMeasurable) (integrable_const _) hb hl
  simp only [integral_zero] at H
  have K := (Complex.continuous_re.tendsto 0).comp H
  apply K.congr'
  refine Eventually.of_forall fun N => ?_
  have he := (h.stopped_mean M ht N).2
  change (∫ ω, (↑((stopped F U M N (M.size N) ω)^2) : ℂ) - R N ω ∂P) = 0 at he
  rw [integral_sub (hw N) (hi N), sub_eq_zero] at he
  change (∫ ω, R N ω ∂P).re = _
  rw [← he]
  exact congrArg Complex.re (Complex.ofRealCLM.integral_comp_comm (h.integrable M ht N))

def meshSum (F : S → S → ℝ) (U : ℝ → Ω → S) {T : ℝ} (M : Mesh T) (N : ℕ) (ω : Ω) :=
  ∑ j ∈ Finset.range (M.size N), increments F U M N ω j

theorem Flat.vanish (h : Flat P ℱ U F G) (M : Mesh T) (ht : 0 ≤ T) :
    TendstoInMeasure P (meshSum F U M) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  let c := min ε 1
  have hc : 0 < c := lt_min hε zero_lt_one
  have lim := (h.second_moment M ht).div_const (c^2)
  rw [zero_div] at lim
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun N => ?_) lim
  have hi := h.integrable M ht N
  refine (le_div_iff₀ (by positivity : 0 < c^2)).mpr ?_
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg c)).trans
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi (c^2))
  intro ω hω
  change ε ≤ ‖meshSum F U M N ω - 0‖ at hω
  rw [sub_zero, Real.norm_eq_abs] at hω
  change c ^ 2 ≤ (stopped F U M N (M.size N) ω)^2
  rw [← sq_abs (stopped _ _ _ _ _ _)]
  apply pow_le_pow_left₀ hc.le
  rcases stop_or (increments F U M N ω) (M.size N) with he | he
  · rw [stopped, he]
    exact (min_le_left _ _).trans hω
  · exact (min_le_right _ _).trans he.le

end FlagAreas.Area
