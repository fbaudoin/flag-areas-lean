module

public import FlagAreas.Construction.Past

/-! From the past-event identities to martingales and deterministic localizations. -/

open Filter MeasureTheory Topology Set
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Construction

section

variable {Ω E : Type*} [m : MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {M : ℝ → Ω → E}

structure Fair (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (M : ℝ → Ω → E) : Prop where
  meas : ∀ t : ℝ≥0, StronglyMeasurable[ℱ t] (M t)
  int : ∀ t : ℝ≥0, Integrable (M t) P
  eq : ∀ s t : ℝ≥0, s ≤ t → ∀ A, MeasurableSet[ℱ s] A →
    (∫ x in A, M s x ∂P) = ∫ x in A, M t x ∂P

variable [IsFiniteMeasure P]

theorem Fair.martingale (h : Fair P ℱ M) : Martingale (fun t : ℝ≥0 => M t) ℱ P := by
  refine ⟨h.meas, fun {s t} hst => EventuallyEq.symm ?_⟩
  exact ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (h.int t)
    (fun _ _ _ => (h.int s).integrableOn) (fun A hA _ => h.eq s t hst A hA)
    (h.meas s).aestronglyMeasurable

omit [IsFiniteMeasure P] [CompleteSpace E] in
theorem Fair.stop (h : Fair P ℱ M) (r : ℝ≥0) :
    Fair P ℱ (fun t => M (min t r)) := by
  constructor
  · intro t
    exact (h.meas (min t r)).mono (ℱ.mono (min_le_left _ _))
  · intro t
    exact h.int (min t r)
  · intro s t hst A ha
    rcases le_total r s with hr | hr
    · simp [min_eq_right (show (r:ℝ) ≤ s from hr),
        min_eq_right (show (r:ℝ) ≤ t from hr.trans hst)]
    · simp only [min_eq_left (show (s:ℝ) ≤ r from hr)]
      exact h.eq s (min t r) (le_min hst hr) A ha

theorem Fair.localTest {F G : ℝ → Ω → E} (h : Fair P ℱ (compensated F G)) :
    LocalTest P ℱ F G :=
  LocalTest.of_stopped (fun k _ => k) (ae_of_all _ fun _ => tendsto_natCast_atTop_atTop)
    (fun k => (h.stop k).martingale)

end

variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : Measure (Raw ℝ S)} {Y : ℝ → Raw ℝ S → S} {F G : S → ℝ}

theorem Version.meas_comp (hv : Version P Y) (hF : Continuous F)
    (hG : Continuous G) (t : ℝ≥0) :
    StronglyMeasurable[history P t] (comp Y F G t) := by
  let c (u : ℝ) := min (max u 0) (t:ℝ)
  have hc : Continuous c := by unfold c; fun_prop
  have hn : ∀ u, 0 ≤ c u := fun u => le_min (le_max_right _ _) t.val_nonneg
  have hm : ∀ u, Measurable[history P t] (Y (c u)) :=
    fun u => hv.adapted (hn u) (min_le_right _ _)
  have ht := hv.adapted (t := t) t.val_nonneg le_rfl
  have he : comp Y F G t = fun x => F (Y t x) - ∫ u in Ioc (0:ℝ) t, G (Y (c u) x) := by
    funext x
    unfold comp compensated accumulated
    have ht0 : (0:ℝ) ≤ (t:ℝ) := t.val_nonneg
    simp only [intervalIntegral.integral_of_le ht0]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    simp [c, hu.1.le, hu.2]
  rw [he]
  let _ := history P t
  have h : Measurable (Function.uncurry (fun u x => G (Y (c u) x))) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun x => hG.comp ((hv.cont x).comp_continuous hc hn))
      (fun u => hG.measurable.comp (hm u))
  exact (hF.measurable.comp ht).stronglyMeasurable.sub
    (h.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc 0 (t:ℝ))))

variable [CompactSpace S] [IsProbabilityMeasure P] {D : Type*} [Fintype D] [Nonempty D]
    {a : S} {J : ℕ → S → D → S} {l : Filter ℕ} [l.NeBot] {q : S → S → ℝ} {C : ℝ}

theorem Limit.fair (h : Limit a J P l) (b : Control J q C) (hv : Version P Y)
    (hF : Continuous F) (hG : Continuous G) (hc : Consistent J F G) :
    Fair P (history P) (comp Y F G) := by
  refine ⟨hv.meas_comp hF hG, fun t => hv.integrable hF hG t.val_nonneg, ?_⟩
  intro s t hst A ha
  have hi := hv.integrable hF hG s.val_nonneg
  have hj := hv.integrable hF hG t.val_nonneg
  have hz := zero_history (hj.sub hi)
    (fun _ hp => h.zero b hv hF hG hc hp s.val_nonneg hst) ha
  simp only [Pi.sub_apply] at hz
  rw [integral_sub hj.integrableOn hi.integrableOn, sub_eq_zero] at hz
  exact hz.symm

end FlagAreas.Construction
