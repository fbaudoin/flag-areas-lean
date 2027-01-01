module

public import FlagAreas.Immersion.Compare

/-! Transfer an arbitrary past event to a bounded initial weight on another realization. -/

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

variable {T : ℝ≥0}

omit [IsProbabilityMeasure P] in
theorem clip_seen (p : Diffusion P ℱ X) (T : ℝ≥0) :
    Measurable[ℱ T] (Normal.segment X (Normal.elapsed T)) := by
  have he := p.adapted
  let _ := ℱ T
  refine Measurable.of_eval ?_
  intro t
  exact (he (min t T)).mono (ℱ.mono (min_le_right _ _)) le_rfl

theorem clip_law [NeZero n] (p : Diffusion P ℱ X) (q : Diffusion Q 𝒢 Y)
    (hi : P.map (X 0) = Q.map (Y 0)) (T : ℝ≥0) :
    P.map (Normal.segment X (Normal.elapsed T)) = Q.map (Normal.segment Y (Normal.elapsed T)) := by
  let c (z : ℝ≥0 → FullFlag n) (t : ℝ≥0) := z (min t T)
  have hc : Measurable c := Measurable.of_eval fun t => measurable_pi_apply (min t T)
  have H := congrArg (Measure.map c) (p.law q hi)
  rw [Measure.map_map hc p.meas,Measure.map_map hc q.meas] at H
  exact H

omit [IsProbabilityMeasure Q] in
theorem density_le {v : Γ → ℝ≥0∞} (h : v ≤ᵐ[Q] 1) : Q.withDensity v ≤ Q := by
  simpa only [withDensity_one] using withDensity_mono h

theorem match_event [NeZero n] (p : Diffusion P ℱ X) (q : Diffusion Q 𝒢 Y)
    (hi : P.map (X 0) = Q.map (Y 0)) (ha : MeasurableSet[ℱ T] A) :
    ∃ v : Γ → ℝ≥0∞, Measurable[𝒢 T] v ∧ v ≤ᵐ[Q] 1 ∧
      (P.restrict A).map (Affine.flags X) = (Q.withDensity v).map (Affine.flags Y) := by
  let R := Normal.segment X (Normal.elapsed T)
  let L := Normal.segment Y (Normal.elapsed T)
  let μ := (P.restrict A).map R
  let ν := Q.map L
  have hm : Measurable R := segment_meas p (elapsed_nn _)
  have hn : Measurable L := segment_meas q (elapsed_nn _)
  have hle : μ ≤ ν := (Measure.map_mono Measure.restrict_le_self hm).trans_eq (clip_law p q hi T)
  let v := μ.rnDeriv ν ∘ L
  have hv : Measurable[𝒢 T] v := (Measure.measurable_rnDeriv μ ν).comp (clip_seen q T)
  have hb : v ≤ᵐ[Q] 1 := ae_of_ae_map hn.aemeasurable (Measure.rnDeriv_le_one_of_le hle)
  have : IsFiniteMeasure (Q.withDensity v) := isFiniteMeasure_of_le _ (density_le hb)
  refine ⟨v,hv,hb,compare_law p q ha hv ?_⟩
  change μ = (Q.withDensity v).map L
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le hle)]
  ext E he
  rw [withDensity_apply _ he,Measure.map_apply hn he,withDensity_apply _ (hn he)]
  unfold ν
  rw [Measure.restrict_map hn he,lintegral_map (Measure.measurable_rnDeriv _ _) hn]
  rfl

theorem martingale_mean {v : Γ → ℝ≥0∞} (hv : Measurable[𝒢 T] v) (hb : v ≤ᵐ[Q] 1)
    {M : ℝ≥0 → Γ → ℂ} (h : Martingale M 𝒢 Q) {u : ℝ≥0} (hu : T ≤ u) :
    (∫ y, M T y ∂Q.withDensity v) = ∫ y, M u y ∂Q.withDensity v := by
  have hm := hv.mono (𝒢.le T) le_rfl
  have ht : ∀ᵐ y ∂Q, v y < ⊤ := hb.mono fun _ hy => hy.trans_lt ENNReal.one_lt_top
  let f (y : Γ) := (v y).toReal
  have hf : Measurable[𝒢 T] f := hv.ennreal_toReal
  have hi : Integrable (f • M u) Q :=
    (integrable_withDensity_iff_integrable_smul' hm ht).mp
      ((h.integrable u).mono_measure (density_le hb))
  have K := condExp_smul_of_aestronglyMeasurable_left hf.aestronglyMeasurable hi (h.integrable u)
  rw [integral_withDensity_eq_integral_toReal_smul hm ht,
    integral_withDensity_eq_integral_toReal_smul hm ht]
  change (∫ y, (f • M T) y ∂Q) = ∫ y, (f • M u) y ∂Q
  rw [← integral_condExp (𝒢.le T) (f := f • M u),integral_congr_ae K]
  apply integral_congr_ae
  filter_upwards [h.condExp_ae_eq hu] with y hy
  exact congrArg (fun z : ℂ => f y • z) hy.symm

end FlagAreas.Immersion
