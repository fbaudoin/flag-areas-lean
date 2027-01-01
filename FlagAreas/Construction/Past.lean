module

public import FlagAreas.Construction.Compensation

/-! A filtration containing all observations of the continuous version. -/

open scoped NNReal
open Filter MeasureTheory Topology Set

@[expose] public noncomputable section

namespace FlagAreas.Construction

variable {S : Type*} [MetricSpace S] {P : Measure (Raw ℝ S)} {s t : ℝ}

/-- Measurable events whose indicators admit a bounded continuous approximation
from the raw past, up to null sets. -/
def events (P : Measure (Raw ℝ S)) (s : ℝ) : Set (Set (Raw ℝ S)) :=
  {A | MeasurableSet A ∧ ∃ f : ℕ → Raw ℝ S → ℝ, (∀ n, Test s (f n)) ∧
    ∀ᵐ x ∂P, Tendsto (fun n => f n x) atTop (𝓝 (A.indicator (fun _ => (1:ℝ)) x))}

theorem events_pi (P : Measure (Raw ℝ S)) (s : ℝ) : IsPiSystem (events P s) := by
  rintro A ⟨ha,f,hf,he⟩ B ⟨hb,g,hg,hd⟩ _
  refine ⟨ha.inter hb, fun n x => f n x * g n x, fun n => ?_, ?_⟩
  · refine ⟨(hf n).continuous.mul (hg n).continuous, fun x => ?_, fun x y h => ?_⟩
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((hf n).bound x)).trans ((hg n).bound x)
    · dsimp only; rw [(hf n).past x y h, (hg n).past x y h]
  · filter_upwards [he,hd] with x hx hy
    by_cases h : x ∈ A <;> by_cases k : x ∈ B <;> simpa [h,k] using hx.mul hy

def history (P : Measure (Raw ℝ S)) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Raw ℝ S)) where
  seq t := MeasurableSpace.generateFrom (events P t)
  mono' := by
    intro s t h
    apply MeasurableSpace.generateFrom_mono
    rintro A ⟨ha,f,hf,he⟩
    exact ⟨ha,f,fun n => (hf n).mono h,he⟩
  le' _ := MeasurableSpace.generateFrom_le fun _ h => h.1

variable [MeasurableSpace S] [BorelSpace S] {Y : ℝ → Raw ℝ S → S}

theorem Version.adapted (hv : Version P Y) {t : ℝ≥0} (hs : 0 ≤ s) (ht : s ≤ t) :
    Measurable[history P t] (Y s) := by
  refine @measurable_of_isClosed S _ _ _ _ (history P t) (Y s) ?_
  intro A hA
  refine MeasurableSpace.measurableSet_generateFrom (s := events P t) ?_
  refine ⟨(hv.meas s) hA.measurableSet,
    fun n x => (thickenedIndicator (mesh_pos n) A (Raw.eval s x) : ℝ), fun n => ?_, ?_⟩
  · refine ⟨NNReal.continuous_coe.comp
      ((thickenedIndicator (mesh_pos n) A).continuous.comp (Raw.continuous_eval s)),
      fun x => ?_, fun x y he => by dsimp only; rw [he s ⟨hs,ht⟩]⟩
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    exact thickenedIndicator_le_one _ _ _
  · filter_upwards [hv.eq s hs] with x hx
    have hh := tendsto_pi_nhds.mp
      (thickenedIndicator_tendsto_indicator_closure mesh_pos mesh_zero A) (Raw.eval s x)
    rw [hA.closure_eq, hx] at hh
    rw [hx]
    by_cases hy : Y s x ∈ A <;>
      simpa [hy, Function.comp_def] using (NNReal.continuous_coe.tendsto _).comp hh

section
omit [MeasurableSpace S] [BorelSpace S]

theorem zero_event {Z : Raw ℝ S → ℝ} (hi : Integrable Z P)
    (hz : ∀ H, Test s H → (∫ x, H x * Z x ∂P) = 0)
    {A : Set (Raw ℝ S)} (ha : A ∈ events P s) :
    (∫ x in A, Z x ∂P) = 0 := by
  obtain ⟨hm,f,hf,he⟩ := ha
  rw [← integral_indicator hm]
  apply tendsto_nhds_unique (f := fun n => ∫ x, f n x * Z x ∂P) (l := atTop)
  · apply tendsto_integral_of_dominated_convergence (fun x => ‖Z x‖)
      (fun n => (hf n).continuous.measurable.aestronglyMeasurable.mul
        hi.aestronglyMeasurable) hi.norm
    · intro n
      filter_upwards with x
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) ((hf n).bound x)
    · filter_upwards [he] with x hx
      by_cases h : x ∈ A <;> simpa [h] using hx.mul_const (Z x)
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hz _ (hf n)).symm)

theorem zero_history {Z : Raw ℝ S → ℝ} (hi : Integrable Z P)
    {r : ℝ≥0} (hz : ∀ H, Test r H → (∫ x, H x * Z x ∂P) = 0)
    {A : Set (Raw ℝ S)} (ha : MeasurableSet[history P r] A) :
    (∫ x in A, Z x ∂P) = 0 := by
  have hall : (∫ x, Z x ∂P) = 0 := by
    simpa using hz (fun _ => 1) ⟨continuous_const, by simp, fun _ _ _ => rfl⟩
  have hle := (history P).le r
  refine MeasurableSpace.induction_on_inter (m := history P r)
    (C := fun B _ => (∫ x in B, Z x ∂P) = 0) rfl (events_pi P r)
    (by simp) (fun _ h => zero_event hi hz h) ?_ ?_ A ha
  · intro B hm ih
    rw [setIntegral_compl (hle _ hm) hi, hall, ih, sub_zero]
  · intro f hd hm ih
    rw [integral_iUnion (fun i => hle _ (hm i)) hd hi.integrableOn]
    simp [ih]

end

end FlagAreas.Construction
