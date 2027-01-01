module

public import FlagAreas.MatrixLimit

/-! Freezing the left endpoint in a parametric martingale test. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Area

variable {Ω Q : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t : ℝ} {Y : Q → Ω → ℂ}

/-- For each fixed parameter the increment has zero conditional mean.
Simple predictable parameters preserve this by summing on the fibers. -/
private theorem freeze_simple
    (hy : ∀ q, Integrable (Y q) P ∧ ∀ e : Set Ω, MeasurableSet[ℱ s.toNNReal] e →
      ∫ ω in e, Y q ω ∂P = 0)
    (u : @SimpleFunc Ω (ℱ s.toNNReal) Q) :
    Integrable (fun ω => Y (u ω) ω) P ∧ (∫ ω, Y (u ω) ω ∂P) = 0 := by
  classical
  let e (q : Q) := u ⁻¹' {q}
  have hm (q : Q) : MeasurableSet[ℱ s.toNNReal] (e q) := @SimpleFunc.measurableSet_fiber Ω Q (ℱ s.toNNReal) u q
  have he (q : Q) : MeasurableSet (e q) := ℱ.le _ _ (hm q)
  have hi (q : Q) (_ : q ∈ (@SimpleFunc.range Ω Q (ℱ s.toNNReal) u)) : Integrable ((e q).indicator (Y q)) P :=
    (hy q).1.indicator (he q)
  have h (ω : Ω) : Y (u ω) ω = ∑ q ∈ (@SimpleFunc.range Ω Q (ℱ s.toNNReal) u), (e q).indicator (Y q) ω := by
    rw [Finset.sum_eq_single (u ω)]
    · simp [e]
    · intro q _ hq
      simp [e, Ne.symm hq]
    · exact fun hn => (hn ((@SimpleFunc.mem_range Ω Q (ℱ s.toNNReal) u _).mpr ⟨ω, rfl⟩)).elim
  simp_rw [h]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [integral_indicator (he q)]
  exact (hy q).2 _ (hm q)

variable [TopologicalSpace Q] [IsProbabilityMeasure P]

theorem freeze (hy : ∀ q, Integrable (Y q) P ∧ ∀ e : Set Ω, MeasurableSet[ℱ s.toNNReal] e →
      ∫ ω in e, Y q ω ∂P = 0)
    (hc : ∀ᵐ ω ∂P, Continuous (fun q => Y q ω))
    {C : ℝ} (hb : ∀ᵐ ω ∂P, ∀ q, ‖Y q ω‖ ≤ C)
    {u : Ω → Q} (hu : StronglyMeasurable[ℱ s.toNNReal] u) :
    Integrable (fun ω => Y (u ω) ω) P ∧ (∫ ω, Y (u ω) ω ∂P) = 0 := by
  have H (k : ℕ) := freeze_simple hy (hu.approx k)
  have lim : ∀ᵐ ω ∂P, Tendsto (fun k => Y (hu.approx k ω) ω) atTop (𝓝 (Y (u ω) ω)) :=
    hc.mono fun ω h => (h.tendsto _).comp (hu.tendsto_approx ω)
  have hm (k : ℕ) := (H k).1.aestronglyMeasurable
  refine ⟨(integrable_const C).mono' (aestronglyMeasurable_of_tendsto_ae atTop hm lim)
    (hb.mono fun ω h => h _), ?_⟩
  have L := tendsto_integral_of_dominated_convergence (fun _ => C) hm (integrable_const _)
    (fun k => hb.mono fun ω h => h _) lim
  exact tendsto_nhds_unique L (tendsto_const_nhds.congr'
    (Eventually.of_forall fun k => (H k).2.symm))


variable {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [CompactSpace Q]
    {U : ℝ → Ω → S} {F G : Q → S → ℂ}

def correction (G : Q → S → ℂ) (U : ℝ → Ω → S) (s t : ℝ) (q : Q) (ω : Ω) : ℂ :=
  ∫ r in s..t, G q (U (max r 0) ω)

theorem freeze_test (hf : Continuous (Function.uncurry F)) (hg : Continuous (Function.uncurry G))
    (p : ∀ q, LocalTest P ℱ (fun r ω => F q (U r ω)) (fun r ω => G q (U r ω)))
    (hp : ∀ᵐ ω ∂P, ContinuousOn (fun r => U r ω) (Ici 0))
    (hs : 0 ≤ s) (hst : s ≤ t) {u : Ω → Q} (hu : StronglyMeasurable[ℱ s.toNNReal] u) :
    let Y := fun ω => F (u ω) (U t ω) - F (u ω) (U s ω) - correction G U s t (u ω) ω
    Integrable Y P ∧ ∫ ω, Y ω ∂P = 0 := by
  obtain ⟨A, ha⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨B, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  let C := max 0 (max A B)
  have hc : 0 ≤ C := le_max_left _ _
  have bound (q : Q) (x : S) : ‖F q x‖ ≤ C ∧ ‖G q x‖ ≤ C :=
    ⟨(ha (q,x) trivial).trans ((le_max_left _ _).trans (le_max_right _ _)),
     (hb (q,x) trivial).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  let Y (q : Q) (ω : Ω) := F q (U t ω) - F q (U s ω) - correction G U s t q ω
  refine freeze (Y := Y) ?_ ?_ (C := C + C + C * |t - s|) ?_ hu
  · intro q
    obtain ⟨v, hstep, he⟩ := local_step (p q) hs hst le_rfl (C := C + C * t)
      (ae_of_all _ fun ω _ hr => comp_bound (fun r _ => bound q (U r ω)) hc hr)
    have hv : Y q =ᵐ[P] v := by
      filter_upwards [he, hp] with ω hω h'
      have hgc : Continuous (fun r : ℝ => G q (U (max r 0) ω)) :=
        hg.comp (continuous_const.prodMk
          (h'.comp_continuous (by fun_prop) (fun r => le_max_right r 0)))
      have H := intervalIntegral.integral_add_adjacent_intervals
        (hgc.intervalIntegrable (μ := volume) (0 : ℝ) s) (hgc.intervalIntegrable (μ := volume) s t)
      simp only [Y, correction, hω, compensated, accumulated, ← H]
      abel
    exact ⟨hstep.int.congr hv.symm, fun e he' =>
      (integral_congr_ae (ae_restrict_of_ae hv)).trans (hstep.mean e he')⟩
  · filter_upwards [hp] with ω hω
    have H : Continuous (fun r : ℝ => U (max r 0) ω) :=
      hω.comp_continuous (by fun_prop) (fun r => le_max_right r 0)
    refine ((hf.comp (continuous_id.prodMk continuous_const)).sub
      (hf.comp (continuous_id.prodMk continuous_const))).sub ?_
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun q r => G q (U (max r 0) ω)) (hg.comp
        (continuous_fst.prodMk (H.comp continuous_snd))) s t
  · exact ae_of_all _ fun ω q => (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (bound q _).1 (bound q _).1))
      (intervalIntegral.norm_integral_le_of_norm_le_const (fun _ _ => (bound q _).2)))

end FlagAreas.Area
