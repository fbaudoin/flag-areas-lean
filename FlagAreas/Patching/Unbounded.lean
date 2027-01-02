module

public import FlagAreas.Patching.Exit
public import FlagAreas.Patching.StoppedChart

/-! Localizing unbounded chart tests. The test only needs a bound at time
zero. Both the test and its drift can be unbounded along the state space. -/

open Filter Topology MeasureTheory Set
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Patching

variable {Ω E : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {F G : ℝ → Ω → ℂ}
    [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {X : ℝ → Ω → E}

theorem unbounded_test (hx : Observed ℱ X) (loc : ∀ x, LocalChart P ℱ X F G x)
    (hp : ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Ici 0))
    (hf : Observed ℱ F) (hg : Observed ℱ G)
    (cf : ∀ᵐ ω ∂P, ContinuousOn (fun t => F t ω) (Ici 0))
    (cg : ∀ᵐ ω ∂P, ContinuousOn (fun t => G t ω) (Ici 0))
    {C : ℝ} (hC : 0 ≤ C) (h0 : ∀ᵐ x ∂P, ‖F 0 x‖ ≤ C) :
    LocalTest P ℱ F G := by
  let Y := version F G
  have hm : Observed ℱ Y := by
    intro t ht
    have H := (version_meas hf hg t.toNNReal).measurable
    rw [Real.coe_toNNReal _ ht] at H
    exact H
  have eq : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → Y t x = compensated F G t x :=
    cg.mono fun _ h _ ht => version_eq h ht
  have cont : ∀ᵐ x ∂P, ContinuousOn (fun t => Y t x) (Ici 0) := by
    filter_upwards [cf,cg,eq] with x h k e
    exact (comp_continuous h k).congr (fun t ht => e t ht)
  let τ := exit Y C
  have past := exit_past hm C
  choose M hM eM using fun k => (past k).version hm cont
  have e (k : ℕ) : ∀ᵐ x ∂P, ∀ t : ℝ≥0, M k t x = stopped (τ k) (compensated F G) t x := by
    filter_upwards [eq,eM k] with x h eh t
    exact (eh t).trans (h _ (le_min t.val_nonneg ((past k).nonneg x)))
  have fair (k : ℕ) : Construction.Fair P ℱ (M k) := by
    refine stopped_fair (past k) hx loc hp cg (hM k) (e k)
      (add_nonneg hC (Nat.cast_nonneg k)) ?_
    filter_upwards [cont,h0,eM k,eq] with x hc h ex hx' t ht
    have h' : ‖Y 0 x‖ ≤ C := by simpa [hx' 0 le_rfl,compensated,accumulated] using h
    rw [show M k t x = Y (min t (τ k x)) x from ex ⟨t,ht⟩]
    exact before_exit hc h' k (le_min ht ((past k).nonneg x)) (min_le_right _ _)
  refine ⟨fun k x => (τ k x).toNNReal,
    cont.mono fun _ h => tendsto_real_toNNReal_atTop.comp (exit_escape h C),
    fun k t => M k t,fun k => (fair k).martingale,?_⟩
  filter_upwards [ae_all_iff.mpr e] with x h k t
  rw [NNReal.coe_min,Real.coe_toNNReal _ ((past k).nonneg x)]
  exact h k t

end FlagAreas.Patching
