module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! From bounded localized martingale tests to the differential Dynkin identity. -/

open MeasureTheory Set Filter Topology
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas

variable {Ω E : Type*} [m : MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Extend the drift constantly to negative times to use the ordinary
fundamental theorem of calculus at time zero. -/
def accumulated (G : ℝ → Ω → E) (t : ℝ) (ω : Ω) : E :=
  ∫ s in (0 : ℝ)..t, G (max s 0) ω

def compensated (F G : ℝ → Ω → E) (t : ℝ) (ω : Ω) : E :=
  F t ω - accumulated G t ω

/-- Each stopped compensation agrees, simultaneously at all times outside a
null set, with a martingale. This permits changes on exceptional paths
even when the filtration is not complete.
Only the stopped martingale property and escape of the times are needed. -/
def LocalTest (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (F G : ℝ → Ω → E) : Prop :=
  ∃ τ : ℕ → Ω → ℝ≥0, (∀ᵐ ω ∂P, Tendsto (fun k => τ k ω) atTop atTop) ∧
    ∃ M : ℕ → ℝ≥0 → Ω → E, (∀ k, Martingale (M k) ℱ P) ∧
      ∀ᵐ ω ∂P, ∀ k t, M k t ω = compensated F G (min t (τ k ω) : ℝ≥0) ω

variable {ℱ : Filtration ℝ≥0 m} {F G : ℝ → Ω → E}

omit [IsProbabilityMeasure P] [CompleteSpace E] in
theorem LocalTest.of_stopped (τ : ℕ → Ω → ℝ≥0)
    (esc : ∀ᵐ ω ∂P, Tendsto (fun k => τ k ω) atTop atTop)
    (hm : ∀ k, Martingale (fun (t : ℝ≥0) ω =>
      compensated F G (min t (τ k ω) : ℝ≥0) ω) ℱ P) : LocalTest P ℱ F G :=
  ⟨τ, esc, _, hm, ae_of_all _ fun _ _ _ => rfl⟩

omit [IsProbabilityMeasure P] [CompleteSpace E] in
theorem LocalTest.congr {F' G' : ℝ → Ω → E} (loc : LocalTest P ℱ F G)
    (h : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → F t ω = F' t ω ∧ G t ω = G' t ω) :
    LocalTest P ℱ F' G' := by
  obtain ⟨τ, esc, M, hm, he⟩ := loc
  refine ⟨τ, esc, M, hm, ?_⟩
  filter_upwards [he, h] with ω heω hω
  intro k t
  rw [heω, compensated, compensated, (hω _ (NNReal.coe_nonneg _)).1]
  have hg : (fun s => G (max s 0) ω) = (fun s => G' (max s 0) ω) :=
    funext fun s => (hω _ (le_max_right s 0)).2
  unfold accumulated
  rw [hg]

/-- Bounds are simultaneous in time so they also hold at the random times. -/
structure BoundedTest (P : Measure Ω) (F G : ℝ → Ω → E) : Prop where
  obs : ∀ t, 0 ≤ t → AEStronglyMeasurable (F t) P
  drift : ∀ t, 0 ≤ t → AEStronglyMeasurable (G t) P
  paths : ∀ᵐ ω ∂P, ContinuousOn (fun t => G t ω) (Ici 0)
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → ‖F t ω‖ ≤ C ∧ ‖G t ω‖ ≤ C

theorem LocalTest.mean (loc : LocalTest P ℱ F G) (b : BoundedTest P F G)
    (t : ℝ≥0) : Integrable (compensated F G t) P ∧
      (∫ ω, compensated F G t ω ∂P) = ∫ ω, F 0 ω ∂P := by
  obtain ⟨τ, hτ, N, hm, heq⟩ := loc
  obtain ⟨C, hC, hb⟩ := b.bounded
  let M (k : ℕ) (ω : Ω) := compensated F G (min t (τ k ω) : ℝ≥0) ω
  have eq (k : ℕ) (s : ℝ≥0) : N k s =ᵐ[P] fun ω =>
      compensated F G (min s (τ k ω) : ℝ≥0) ω :=
    heq.mono fun ω h => h k s
  have hi (k : ℕ) : AEStronglyMeasurable (M k) P :=
    (((hm k).integrable t).congr (eq k t)).aestronglyMeasurable
  have lim : ∀ᵐ ω ∂P, Tendsto (fun k => M k ω) atTop (𝓝 (compensated F G t ω)) := by
    filter_upwards [hτ] with ω h
    exact tendsto_const_nhds.congr' ((h.eventually (eventually_ge_atTop t)).mono
      fun k hk => by simp only [M, min_eq_left hk])
  have bound : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, s ≤ t → ‖compensated F G s ω‖ ≤ C + C * t := by
    filter_upwards [hb] with ω h
    intro s hs
    apply (norm_sub_le _ _).trans
    refine add_le_add (h s s.2).1 ?_
    have H : ‖accumulated G s ω‖ ≤ C * |(s : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun r _ => (h (max r 0) (le_max_right _ _)).2)
    rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg s)] at H
    exact H.trans (mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ t from hs) hC)
  refine ⟨(integrable_const (C + C * t)).mono' (aestronglyMeasurable_of_tendsto_ae atTop hi lim)
    (bound.mono fun ω h => h t le_rfl), ?_⟩
  have H := tendsto_integral_of_dominated_convergence (fun _ => C + C * t) hi
    (integrable_const _) (fun k => bound.mono fun ω h => h _ (min_le_left t (τ k ω))) lim
  refine tendsto_nhds_unique H (tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_))
  have he := (hm k).setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ, integral_congr_ae (eq k 0),
    integral_congr_ae (eq k t)] at he
  simpa [M, compensated, accumulated] using he

theorem BoundedTest.dynkin_of_mean (b : BoundedTest P F G)
    (mean : ∀ t : ℝ≥0, Integrable (compensated F G t) P ∧
      (∫ ω, compensated F G t ω ∂P) = ∫ ω, F 0 ω ∂P)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r => ∫ ω, F r ω ∂P) (∫ ω, G t ω ∂P) (Ici 0) t := by
  obtain ⟨C, _, hb⟩ := b.bounded
  have hf (s : ℝ) (hs : 0 ≤ s) : Integrable (F s) P :=
    (integrable_const C).mono' (b.obs s hs) (hb.mono fun ω h => (h s hs).1)
  have hi (s : ℝ) : Integrable (accumulated G s) P := by
    by_cases hs : 0 ≤ s
    · have hcomp : Integrable (compensated F G s) P := (mean ⟨s, hs⟩).1
      refine ((hf s hs).sub hcomp).congr (ae_of_all _ fun ω => ?_)
      simp [compensated]
    · have H : accumulated G s = fun ω => (s - 0) • G 0 ω := by
        funext ω
        rw [accumulated, ← intervalIntegral.integral_const]
        apply intervalIntegral.integral_congr
        rw [uIcc_of_ge (not_le.mp hs).le]
        exact fun r hr => by simp only [max_eq_right hr.2]
      rw [H]
      have hG : Integrable (G 0) P := (integrable_const C).mono' (b.drift 0 le_rfl)
        (hb.mono fun ω h => (h 0 le_rfl).2)
      exact hG.smul _
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := accumulated G) (F' := fun s => G (max s 0))
    (s := univ) (x₀ := t) (bound := fun _ => C) univ_mem
    (Eventually.of_forall fun s => (hi s).aestronglyMeasurable) (hi t)
    (b.drift _ (le_max_right _ _))
    (hb.mono fun ω h s _ => (h _ (le_max_right s 0)).2) (integrable_const _)
    (by
      filter_upwards [b.paths] with ω h
      intro s _
      have hc : Continuous (fun r : ℝ => G (max r 0) ω) :=
        h.comp_continuous (by fun_prop) (fun _ => le_max_right _ _)
      exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt)
  have eq (s : ℝ) (hs : 0 ≤ s) :
      (∫ ω, F s ω ∂P) = (∫ ω, accumulated G s ω ∂P) + ∫ ω, F 0 ω ∂P := by
    have Hs : (∫ ω, F s ω - accumulated G s ω ∂P) = ∫ ω, F 0 ω ∂P :=
      (mean ⟨s, hs⟩).2
    rw [integral_sub (hf s hs) (hi s)] at Hs
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp Hs
  have D := H.2
  rw [max_eq_left ht] at D
  exact (D.add_const _).hasDerivWithinAt.congr eq (eq t ht)

theorem LocalTest.dynkin (loc : LocalTest P ℱ F G) (b : BoundedTest P F G)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r => ∫ ω, F r ω ∂P) (∫ ω, G t ω ∂P) (Ici 0) t :=
  b.dynkin_of_mean (loc.mean b) t ht

end FlagAreas
