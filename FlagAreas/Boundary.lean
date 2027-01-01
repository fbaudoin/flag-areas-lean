module

public import FlagAreas.LimitLaw
public import FlagAreas.Weight

/-! Removing the terminal weight in §4.4 by cutting off a neighborhood of the faces. -/

open Filter Topology MeasureTheory Set

@[expose] public section

namespace FlagAreas

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private theorem weight_bounds {t : ℝ} (ht : 0 < t) (u : Fin n → ℝ)
    {y : Fin n → ℝ} (hy : ∀ j, y j ∈ Icc (0 : ℝ) 1) :
    terminalWeight u t y ∈ Icc (0 : ℝ) 1 := by
  have hp (j : Fin n) : 0 ≤ y j ^ (|u j| / 2 / t) := Real.rpow_nonneg (hy j).1 _
  constructor
  · exact Finset.prod_nonneg (fun j _ => hp j)
  · unfold terminalWeight
    exact (Finset.prod_le_prod₀ (fun j _ => hp j)
      (g := fun _ => (1 : ℝ)) (fun j _ =>
        Real.rpow_le_one (hy j).1 (hy j).2 (by positivity))).trans_eq (by simp)

private theorem measurable_weight {t : ℝ} (ht : 0 < t) (u : Fin n → ℝ)
    {Y : Ω → Fin n → ℝ} (hY : ∀ j, Measurable fun ω => Y ω j) :
    Measurable (fun ω => terminalWeight u t (Y ω)) := by
  have hc : Continuous (terminalWeight u t) := by
    unfold terminalWeight
    exact continuous_finsetProd _ fun j _ =>
      (continuous_apply j).rpow_const (fun _ => Or.inr (by positivity))
  exact hc.measurable.comp (Measurable.of_eval hY)

/-- For every tolerance one can find a fixed strip along the faces whose
probability is eventually smaller than that tolerance. -/
def AvoidsBoundary (P : Measure Ω) (Y : ℝ → Ω → Fin n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, δ ∈ Ioc (0 : ℝ) 1 ∧
    ∀ᶠ t in atTop, P.real {ω | ∃ j, Y t ω j < δ} < ε

theorem deficit_tendsto {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ → Ω → Fin n → ℝ} (hY : ∀ t j, Measurable fun ω => Y t ω j)
    (box : ∀ t, 0 < t → ∀ᵐ ω ∂P, ∀ j, Y t ω j ∈ Icc (0 : ℝ) 1)
    (avoid : AvoidsBoundary P Y) (u : Fin n → ℝ) :
    Tendsto (fun t => ∫ ω, 1 - terminalWeight u t (Y t ω) ∂P) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun ε hε => ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    apply ha.trans_le
    exact integral_nonneg_of_ae ((box t ht).mono fun ω h =>
      sub_nonneg.mpr (weight_bounds ht u h).2)
  obtain ⟨δ, hδ, hstrip⟩ := avoid (ε / 2) (half_pos hε)
  have hc := terminalWeight_tendsto (x := fun _ : Fin n => δ) (fun _ => hδ.1) u
  have hsmall := (hc.const_sub 1).eventually
    (gt_mem_nhds (show (1 : ℝ) - 1 < ε / 2 by simpa using half_pos hε))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hstrip, hsmall] with t ht hprob hcut
  let S := {ω | ∃ j, Y t ω j < δ}
  have hs : MeasurableSet S := by
    unfold S
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun j => measurableSet_lt (hY t j) measurable_const
  let c := 1 - terminalWeight u t (fun _ => δ)
  have hc0 : 0 ≤ c := sub_nonneg.mpr
    (weight_bounds ht u (y := fun _ => δ) (fun _ => ⟨hδ.1.le, hδ.2⟩)).2
  calc
    _ ≤ ∫ ω, S.indicator (1 : Ω → ℝ) ω + c ∂P := by
      apply integral_mono_of_nonneg
      · exact (box t ht).mono fun ω h => sub_nonneg.mpr (weight_bounds ht u h).2
      · exact ((integrable_const (1 : ℝ)).indicator hs).add (integrable_const c)
      filter_upwards [box t ht] with ω hω
      by_cases hw : ω ∈ S
      · rw [indicator_of_mem hw, Pi.one_apply]
        exact (sub_le_self _ (weight_bounds ht u hω).1).trans (le_add_of_nonneg_right hc0)
      rw [indicator_of_notMem hw, zero_add]
      apply sub_le_sub_left
      exact Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hδ.1.le _)
        (fun j _ => Real.rpow_le_rpow hδ.1.le (le_of_not_gt fun h => hw ⟨j, h⟩) (by positivity))
    _ = P.real S + c := by
      have hi : Integrable (S.indicator (1 : Ω → ℝ)) P := (integrable_const (1 : ℝ)).indicator hs
      rw [integral_add hi (integrable_const c),
        integral_indicator_one hs]
      simp
    _ < ε := (add_lt_add hprob hcut).trans_eq (add_halves ε)

/-- Transfer a limit of weighted transforms to weak convergence. -/
theorem tendsto_limitLaw_of_weighted_tendsto (hn : 2 ≤ n)
    (P : ProbabilityMeasure Ω) (X : ℝ → Ω → State n) (Y : ℝ → Ω → Fin n → ℝ)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t j, Measurable fun ω => Y t ω j)
    (box : ∀ t, 0 < t → ∀ᵐ ω ∂(P : Measure Ω), ∀ j, Y t ω j ∈ Icc (0 : ℝ) 1)
    (avoid : AvoidsBoundary P Y)
    (lim : ∀ u : State n, Tendsto (fun t =>
      ∫ ω, (terminalWeight u t (Y t ω) : ℂ) *
        Complex.exp (↑(inner ℝ (X t ω) u) * Complex.I) ∂P)
      atTop (𝓝 (limitValue u : ℂ))) :
    Tendsto (fun t => P.map (X t)) atTop (𝓝 (limitLaw n)) := by
  refine tendsto_iff_seq_tendsto.mpr fun times ht => ?_
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun u => ?_
  rw [charFun_limitLaw hn]
  apply ((lim u).comp ht).congr_dist
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((deficit_tendsto hY box avoid u).comp ht) (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  let t := times i
  have ht : 0 < t := hi
  simp only [Function.comp_apply, charFun_apply, ProbabilityMeasure.toMeasure_map,
    integral_map (hX (times i)).aemeasurable (by fun_prop :
      AEStronglyMeasurable (fun x : State n => Complex.exp (↑(inner ℝ x u) * Complex.I))
        ((P : Measure Ω).map (X (times i))))]
  let w (ω : Ω) := terminalWeight u t (Y t ω)
  let z (ω : Ω) := Complex.exp (↑(inner ℝ (X t ω) u) * Complex.I)
  have hz : Measurable z := by unfold z; fun_prop
  have hw : Measurable w := measurable_weight ht u (hY t)
  have hw01 : ∀ᵐ ω ∂(P : Measure Ω), w ω ∈ Icc (0 : ℝ) 1 :=
    (box t ht).mono fun _ h => weight_bounds ht u h
  have hu (ω : Ω) : ‖z ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hi : Integrable z (P : Measure Ω) :=
    (integrable_const (1 : ℝ)).mono' hz.aestronglyMeasurable (ae_of_all _ fun ω => (hu ω).le)
  have hw' : Integrable w (P : Measure Ω) := by
    refine (integrable_const (1 : ℝ)).mono' hw.aestronglyMeasurable ?_
    filter_upwards [hw01] with ω h
    simpa [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  refine weight_error (phase := z) (w := w) (ae_of_all _ hu)
    (hw01.mono fun _ h => h.2) hi ?_ ((integrable_const _).sub hw')
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [hw01] with ω h
  rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

/-- The area limit for any pair of processes satisfying the integrated
identity and boundary control. X is already divided by time. -/
theorem tendsto_limitLaw_of_boundary (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : ∀ j, 0 < x j)
    (P : ProbabilityMeasure Ω) (X : ℝ → Ω → State n) (Y : ℝ → Ω → Fin n → ℝ)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t j, Measurable fun ω => Y t ω j)
    (box : ∀ t, 0 < t → ∀ᵐ ω ∂(P : Measure Ω), ∀ j, Y t ω j ∈ Icc (0 : ℝ) 1)
    (avoid : AvoidsBoundary P Y)
    (identity : ∀ (u : State n) (t : ℝ), 0 < t →
      (∫ ω, (terminalWeight u t (Y t ω) : ℂ) *
        Complex.exp (↑(inner ℝ (X t ω) u) * Complex.I) ∂(P : Measure Ω)) = (weightedRhs x u t : ℂ)) :
    Tendsto (fun t => P.map (X t)) atTop (𝓝 (limitLaw n)) := by
  refine tendsto_limitLaw_of_weighted_tendsto hn P X Y hX hY box avoid fun u => ?_
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (weightedRhs_tendsto hx u)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (identity u t ht).symm

end FlagAreas
