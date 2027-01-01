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

structure Controlled (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (U : ℝ → Ω → S)
    (F : S → S → ℝ) (G : S × Coeff → S → ℂ) : Prop where
  observed : ∀ t, 0 ≤ t → StronglyMeasurable[ℱ t.toNNReal] (U t)
  paths : ∀ᵐ ω ∂P, ContinuousOn (fun s => U s ω) (Ici 0)
  obs : Continuous (Function.uncurry F)
  drift : Continuous (Function.uncurry G)
  diagonal : ∀ x, F x x = 0
  test : ∀ p, LocalTest P ℱ (fun t ω => squareTest F p (U t ω)) (fun t ω => G p (U t ω))

theorem Controlled.stopped_mean (h : Controlled P ℱ U F G) (M : Mesh T) (ht : 0 ≤ T) (N : ℕ) :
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

theorem Controlled.integrable (h : Controlled P ℱ U F G) (M : Mesh T) (ht : 0 ≤ T) (N : ℕ) :
    Integrable (fun ω => (stopped F U M N (M.size N) ω)^2) P := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.obs.continuousOn
  have hm := (stopped_measurable M ht h.observed h.obs N (M.size N)).mono (ℱ.le _) le_rfl
  refine (integrable_const ((1 + max C 0)^2)).mono' (hm.pow_const 2).aestronglyMeasurable ?_
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (stop_bound _ (le_max_right C 0)
    (fun j => (hC (U (M.time N j) ω, U (M.time N (j+1)) ω) trivial).trans
      (le_max_left _ _)) _) _


theorem Controlled.second_moment (h : Controlled P ℱ U F G) (M : Mesh T) (ht : 0 ≤ T)
    {b : ℝ} (hb₀ : 0 ≤ b) (hd : ∀ x c, ‖G (x,c) x‖ ≤ b) {η : ℝ} (hη : b * T < η) :
    ∀ᶠ N in atTop, (∫ ω, (stopped F U M N (M.size N) ω)^2 ∂P) < η := by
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
  let excess (N : ℕ) (ω : Ω) := max ((R N ω).re - b * T) 0
  have hi' (N : ℕ) : Integrable (excess N) P :=
    ((hi N).re.sub (integrable_const _)).sup (integrable_const _)
  have he (N : ℕ) : ∀ᵐ ω ∂P, ‖excess N ω‖ ≤ max C 0 * T := by
    filter_upwards [hb N] with ω hω
    unfold excess
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_self _ (mul_nonneg hb₀ ht)).trans
      ((Complex.re_le_norm _).trans hω)) ((norm_nonneg _).trans hω)
  have hl : ∀ᵐ ω ∂P, Tendsto (fun N => excess N ω) atTop (𝓝 0) := by
    filter_upwards [h.paths] with ω hω
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let d := ε / (T+1)
    have hd' : 0 < d := by unfold d; positivity
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous h.drift) d hd'
    filter_upwards [M.small ht (hω.mono Icc_subset_Ici_self) hδ] with N hN
    have H : ‖R N ω‖ ≤ (d+b) * T := by
      refine remainder_bound M ht _ _ _ (by positivity) ?_
      intro j hj t ht'
      let x := U (M.time N j) ω
      let q := controls F U M N j ω
      have H' := hu (a := ((x,q), U t ω)) (b := ((x,q), x))
        (by simpa [Prod.dist_eq, x] using hN j hj t ht')
      rw [dist_eq_norm] at H'
      exact (norm_le_norm_sub_add _ (G (x,q) x)).trans (add_le_add H'.le (hd x q))
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    refine max_lt ?_ hε
    have H' : d*T < ε := by
      unfold d
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith [(Complex.re_le_norm _).trans H]
  have H := tendsto_integral_of_dominated_convergence (fun _ => max C 0 * T)
    (fun N => (hi' N).aestronglyMeasurable) (integrable_const _) he hl
  simp only [integral_zero] at H
  filter_upwards [H.eventually (gt_mem_nhds (sub_pos.mpr hη))] with N hN
  have hx := (h.stopped_mean M ht N).2
  change (∫ ω, (↑((stopped F U M N (M.size N) ω)^2) : ℂ) - R N ω ∂P) = 0 at hx
  rw [integral_sub (hw N) (hi N), sub_eq_zero] at hx
  have H' := integral_mono ((hi N).re.sub (integrable_const (b*T))) (hi' N)
    (fun _ => le_max_left _ _)
  simp only [Pi.sub_apply] at H'
  rw [integral_sub (hi N).re (integrable_const _), integral_const,
    probReal_univ, one_smul, integral_re (hi N), ← hx,
    integral_complex_ofReal] at H'
  exact (sub_lt_sub_iff_right (b*T)).mp (H'.trans_lt hN)

def meshSum (F : S → S → ℝ) (U : ℝ → Ω → S) {T : ℝ} (M : Mesh T) (N : ℕ) (ω : Ω) :=
  ∑ j ∈ Finset.range (M.size N), increments F U M N ω j

theorem Controlled.tail (h : Controlled P ℱ U F G) (M : Mesh T) (ht : 0 ≤ T)
    {b : ℝ} (hb : 0 ≤ b) (hd : ∀ x c, ‖G (x,c) x‖ ≤ b)
    {ε η : ℝ} (hε : 0 < ε) (hη : b * T < η * (min ε 1)^2) :
    ∀ᶠ N in atTop, P.real {ω | ε ≤ ‖meshSum F U M N ω‖} < η := by
  let c := min ε 1
  have hc : 0 < c := lt_min hε zero_lt_one
  filter_upwards [h.second_moment M ht hb hd hη] with N hN
  have hi := h.integrable M ht N
  refine (mul_lt_mul_iff_left₀ (show 0 < c^2 by positivity)).mp (lt_of_le_of_lt ?_ hN)
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg c)).trans
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi (c^2))
  intro ω hω
  change ε ≤ ‖meshSum F U M N ω‖ at hω
  rw [Real.norm_eq_abs] at hω
  change c ^ 2 ≤ (stopped F U M N (M.size N) ω)^2
  rw [← sq_abs (stopped _ _ _ _ _ _)]
  apply pow_le_pow_left₀ hc.le
  rcases stop_or (increments F U M N ω) (M.size N) with he | he
  · rw [stopped, he]
    exact (min_le_left _ _).trans hω
  · exact (min_le_right _ _).trans he.le

structure Flat (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (U : ℝ → Ω → S)
    (F : S → S → ℝ) (G : S × Coeff → S → ℂ) : Prop extends Controlled P ℱ U F G where
  zero : ∀ x c, G (x,c) x = 0

theorem Flat.vanish (h : Flat P ℱ U F G) (M : Mesh T) (ht : 0 ≤ T) :
    TendstoInMeasure P (meshSum F U M) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  simp only [sub_zero]
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun _ =>
    h.trans_le measureReal_nonneg, ?_⟩
  intro η hη
  exact h.tail M ht (le_refl 0) (by simp [h.zero]) hε (by rw [zero_mul]; positivity)

end FlagAreas.Area
