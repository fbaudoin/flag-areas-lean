module

public import FlagAreas.Berger.Brownian

/-! Sublinear growth from Brownian time inversion and a continuous version. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Clock

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}

theorem strong_law (h : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    ∀ᵐ ω ∂P, Tendsto (fun s : ℝ => B s.toNNReal ω / s) atTop (𝓝 0) := by
  let V (t : ℝ≥0) (ω : Ω) := (t:ℝ) * B (1/t) ω
  have hv : IsPreBrownianReal V P := h.toIsPreBrownianReal.inv
  obtain ⟨Y,_,hc,he⟩ := (fourth_of_preBrownian hv
    (fun _ => measurable_const.mul (hm _))).modification
  let d := TopologicalSpace.denseSeq (Ioi (0 : ℝ))
  have hd : ∀ᵐ ω ∂P, ∀ i, V (d i).val.toNNReal ω = Y (d i) ω :=
    ae_all_iff.mpr fun i => he _ (d i).property.le
  filter_upwards [hd,he 0 le_rfl,h.cont] with ω hw h₀ hc'
  have hy : Y 0 ω = 0 := by simpa [V] using h₀.symm
  have hg : Continuous (fun t : Ioi (0:ℝ) => V t.val.toNNReal ω) := by
    have hh : ∀ t : Ioi (0:ℝ), t.val.toNNReal ≠ 0 :=
      fun t => (Real.toNNReal_pos.mpr t.property).ne'
    exact (by fun_prop : Continuous (fun t : Ioi (0:ℝ) => (t.val.toNNReal:ℝ))).mul
      (hc'.comp (continuous_const.div (by fun_prop) hh))
  have hf : Continuous (fun t : Ioi (0:ℝ) => Y t ω) :=
    (hc ω).comp_continuous continuous_subtypeVal (fun t => t.property.le)
  have heq := (TopologicalSpace.denseRange_denseSeq (Ioi (0:ℝ))).equalizer hg hf (funext hw)
  have H := (hc ω 0 le_rfl).mono (Ioi_subset_Ici_self (a := 0))
  change Tendsto (fun t => Y t ω) (𝓝[>] 0) (𝓝 (Y 0 ω)) at H
  rw [hy] at H
  refine (H.comp tendsto_inv_atTop_nhdsGT_zero).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  have e := congrFun heq ⟨s⁻¹,inv_pos.mpr hs⟩
  change Y (s⁻¹) ω = _
  rw [← e]
  simp [V,Real.toNNReal_inv,hs.le,div_eq_mul_inv,mul_comm]

end FlagAreas.Clock
