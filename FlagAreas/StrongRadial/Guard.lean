module

public import FlagAreas.StrongRadial.Equation

/-! Adapted localization away from the boundary using countably many observations. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.StrongRadial

open FlagAreas.Strong (Bound)
variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ 𝒢 : Filtration ℝ≥0 m} {X Y : ℝ → Ω → Coord n} {B : Noise n Ω}
    {s t T d R δ : ℝ} {M : Mesh t}
    [IsProbabilityMeasure P] {c : Rates n}


open TopologicalSpace

def safe (X : ℝ → Ω → Coord n) (δ t : ℝ) :=
  {ω | ∀ k : ℕ, ∀ i, δ ≤ X (min t (denseSeq ℝ≥0 k : ℝ)) ω i}

omit [IsProbabilityMeasure P] in
theorem Solution.safe_meas (p : Solution P ℱ X B c) (δ : ℝ) (ht : 0 ≤ t) :
    MeasurableSet[ℱ t.toNNReal] (safe X δ t) := by
  have hseen := p.seen
  let _ := ℱ t.toNNReal
  simp only [safe,ofPred_forall]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun i => ?_
  have h := (hseen _ (le_min ht (denseSeq ℝ≥0 k).val_nonneg)).mono
    (ℱ.mono (Real.toNNReal_mono (min_le_left _ _))) le_rfl
  exact measurableSet_le measurable_const ((measurable_pi_apply i).comp h)

omit m in
theorem safe_iff {ω : Ω} (h : ContinuousOn (fun s => X s ω) (Ici 0)) (ht : 0 ≤ t) :
    ω ∈ safe X δ t ↔ ∀ s ∈ Icc 0 t, ∀ i, δ ≤ X s ω i := by
  constructor
  · intro hw s hs i
    have hc : Continuous (fun a : ℝ≥0 => X (min t a) ω i) :=
      (continuous_apply i).comp (h.comp_continuous (continuous_const.min NNReal.continuous_coe)
        fun a => le_min ht a.val_nonneg)
    have H := (denseRange_denseSeq ℝ≥0).induction_on (⟨s,hs.1⟩ : ℝ≥0)
      (p := fun a => δ ≤ X (min t a) ω i) (isClosed_le continuous_const hc) (fun k => hw k i)
    change δ ≤ X (min t s) ω i at H
    rwa [min_eq_right hs.2] at H
  exact fun H k => H _ ⟨le_min ht (denseSeq ℝ≥0 k).val_nonneg,min_le_left _ _⟩

def threshold (k : ℕ) := 1 / ((k:ℝ)+1)

theorem threshold_mem (k : ℕ) : threshold k ∈ Ioc (0:ℝ) 1 :=
  ⟨by unfold threshold; positivity,by unfold threshold; rw [div_le_iff₀ (by positivity)]; simp⟩

omit [IsProbabilityMeasure P] in
theorem Solution.eventually_safe (p : Solution P ℱ X B c) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∈ safe X (threshold k) t := by
  filter_upwards [p.paths] with ω hw
  have H (i : Fin n) : ∀ᶠ k in atTop, ∀ s ∈ Icc 0 t, threshold k ≤ X s ω i := by
    obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht)
      (((continuous_apply i).comp_continuousOn hw.1).mono Icc_subset_Ici_self)
    obtain ⟨N,hN⟩ := exists_nat_one_div_lt (hw.2 a ha.1 i)
    filter_upwards [eventually_ge_atTop N] with k hk s hs
    exact (one_div_le_one_div_of_le (by positivity : 0 < (N:ℝ)+1)
      (by gcongr)).trans (hN.le.trans (hm hs))
  filter_upwards [eventually_all.mpr H] with k hk
  exact (safe_iff hw.1 ht).mpr fun s hs i => hk i s hs

end FlagAreas.StrongRadial
