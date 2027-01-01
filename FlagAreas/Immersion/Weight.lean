module

public import FlagAreas.Normal.Reversal

/-! A density known at an earlier time preserves subsequent transitions. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Immersion

open FlagAreas.Normal FlagAreas.Construction
open scoped ENNReal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

variable {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} {𝒢 : Filtration ℝ≥0 k}
    {Y : ℝ → Γ → FullFlag n} {V' : ℝ → Γ → Frame n}
    {s t : ℝ} {A : Set Ω} {B : Set Γ} {w : Ω → ℝ≥0∞}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem integrate_known {m' : MeasurableSpace Ω} (hle : m' ≤ m)
    {μ ν : @Measure Ω m} (h : ∀ A, MeasurableSet[m'] A → μ A = ν A)
    (hw : Measurable[m'] w) : (∫⁻ x, w x ∂μ) = ∫⁻ x, w x ∂ν := by
  have he : μ.trim hle = ν.trim hle := by
    let _ := m'
    ext A ha
    rw [trim_measurableSet_eq hle ha,trim_measurableSet_eq hle ha,h A ha]
  rw [← lintegral_trim hle hw,← lintegral_trim (μ := ν) hle hw,he]

theorem weighted (p : Diffusion P ℱ X) (q : ContinuousFrame Q 𝒢 V')
    (hq : MatrixProblem direction Q 𝒢 V') (hi : ∀ᵐ y ∂Q, V' 0 y = 1)
    (hs : 0 ≤ s) (ht : s ≤ t) (hw : Measurable[ℱ s.toNNReal] w)
    [IsFiniteMeasure (P.withDensity w)] :
    (P.withDensity w).map (X t) =
      evolve ((P.withDensity w).map (X s)) (Q.map (V' (t-s))) := by
  let ν := Q.map (V' (t-s))
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (observed q (sub_nonneg.mpr ht)).aemeasurable).mpr
      inferInstance
  ext E he
  let g := applyKernel ν (E.indicator (fun _ => 1))
  have mg : Measurable g := kernel_meas ν (measurable_const.indicator he)
  have hn := p.observed (hs.trans ht)
  have hm := p.observed hs
  have H (A : Set Ω) (ha : MeasurableSet[ℱ s.toNNReal] A) :
      P.restrict (X t ⁻¹' E) A = P.withDensity (g ∘ X s) A := by
    have H := p.transition q hq hi hs ha ht
    rw [Measure.restrict_apply (ℱ.le _ _ ha),inter_comm,
      ← Measure.restrict_apply (hn he),← Measure.map_apply hn he,H,
      kernel_event ν _ he,lintegral_map mg hm,withDensity_apply _ (ℱ.le _ _ ha)]
    rfl
  have K := integrate_known (ℱ.le _) (μ := P.restrict (X t ⁻¹' E)) (ν := P.withDensity (g ∘ X s)) H hw
  rw [lintegral_withDensity_eq_lintegral_mul _ (mg.comp hm) (hw.mono (ℱ.le _) le_rfl),
    mul_comm] at K
  rw [Measure.map_apply hn he,withDensity_apply _ (hn he),K,kernel_event ν _ he,
    lintegral_map mg hm]
  exact (lintegral_withDensity_eq_lintegral_mul P (hw.mono (ℱ.le _) le_rfl) (mg.comp hm)).symm

theorem weighted_event (p : Diffusion P ℱ X) (q : ContinuousFrame Q 𝒢 V')
    (hq : MatrixProblem direction Q 𝒢 V') (hi : ∀ᵐ y ∂Q, V' 0 y = 1)
    (hs : 0 ≤ s) (ht : s ≤ t) (hw : Measurable[ℱ s.toNNReal] w)
    [IsFiniteMeasure (P.withDensity w)] (ha : MeasurableSet[ℱ s.toNNReal] A) :
    ((P.withDensity w).restrict A).map (X t) =
      evolve (((P.withDensity w).restrict A).map (X s)) (Q.map (V' (t-s))) := by
  have E : P.withDensity (A.indicator w) = (P.withDensity w).restrict A := by
    rw [withDensity_indicator (ℱ.le _ _ ha),restrict_withDensity (ℱ.le _ _ ha)]
  have : IsFiniteMeasure (P.withDensity (A.indicator w)) := E.symm ▸ inferInstanceAs
    (IsFiniteMeasure ((P.withDensity w).restrict A))
  rw [← E]
  exact weighted p q hq hi hs ht (hw.indicator ha)

end FlagAreas.Immersion
