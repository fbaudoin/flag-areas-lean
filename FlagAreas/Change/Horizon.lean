module

public import FlagAreas.Change.Martingale

/-! Equivalent finite-horizon probability measures, consistent on the observed sigma fields. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Gaussian
open FlagAreas.Geometry FlagAreas.Endpoint FlagAreas.Patching
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Change

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t T : ℝ} {Y : ℝ → Ω → Coord n}
    {u x : Coord n} {B : Cov n} {E : Set Ω} {k : Index n}

variable [IsProbabilityMeasure P]

namespace Model

variable (p : Model P ℱ Y B u x)
include p

omit [IsProbabilityMeasure P] in
theorem density_meas (ht : 0 ≤ t) : Measurable (density B u x Y t) :=
  ((p.obs_likelihood t ht).mono (ℱ.le _) le_rfl).ennreal_ofReal

omit [IsProbabilityMeasure P] in
theorem equivalent (ht : 0 ≤ t) :
    tilted P B u x Y t ≪ P ∧ P ≪ tilted P B u x Y t :=
  ⟨withDensity_absolutelyContinuous _ _,
    withDensity_absolutelyContinuous' (p.density_meas ht).aemeasurable
      (p.positive.mono fun _ hw => (ENNReal.ofReal_pos.mpr (hw t ht)).ne')⟩

theorem measure (ht : 0 ≤ t) (he : MeasurableSet E) :
    tilted P B u x Y t E = ENNReal.ofReal (∫ ω in E, likelihood B u x Y t ω ∂P) := by
  rw [tilted,withDensity_apply _ he,ofReal_integral_eq_lintegral_ofReal
    (p.integrable_likelihood ht).restrict
    (ae_restrict_of_ae (p.positive.mono fun _ hw => (hw t ht).le))]
  rfl

theorem probability (ht : 0 ≤ t) : IsProbabilityMeasure (tilted P B u x Y t) := by
  constructor
  rw [p.measure ht MeasurableSet.univ,Measure.restrict_univ,p.mean ht,ENNReal.ofReal_one]

theorem consistent (ht : 0 ≤ t) (htT : t ≤ T) :
    (tilted P B u x Y T).trim (ℱ.le t.toNNReal) =
    (tilted P B u x Y t).trim (ℱ.le t.toNNReal) := by
  refine @Measure.ext _ (ℱ t.toNNReal) _ _ fun E hE => ?_
  have hm := ℱ.le _ _ hE
  rw [trim_measurableSet_eq (ℱ.le _) hE,trim_measurableSet_eq (ℱ.le _) hE,
    p.measure (ht.trans htT) hm,p.measure ht hm,p.conserve ht htT hE]

theorem average (ht : 0 ≤ t) (htT : t ≤ T) (he : MeasurableSet[ℱ t.toNNReal] E)
    {f : Ω → ℂ} (hf : Measurable[ℱ t.toNNReal] f) :
    (∫ ω in E, f ω ∂tilted P B u x Y T) =
      ∫ ω in E, (likelihood B u x Y t ω:ℂ) * f ω ∂P := by
  have H : (∫ ω in E, f ω ∂tilted P B u x Y T) = ∫ ω in E, f ω ∂tilted P B u x Y t := by
    rw [integral_trim (ℱ.le _) hf.stronglyMeasurable,← restrict_trim (ℱ.le _) _ he,
      p.consistent ht htT,restrict_trim (ℱ.le _) _ he,← integral_trim (ℱ.le _) hf.stronglyMeasurable]
  rw [H,tilted,restrict_withDensity (ℱ.le _ _ he),
    integral_withDensity_eq_integral_toReal_smul (p.density_meas ht)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [p.positive] with ω hw
  rw [density,ENNReal.toReal_ofReal (hw t ht).le,Complex.real_smul]

theorem shifted (hs : 0 ≤ s) (he : MeasurableSet[ℱ s.toNNReal] E) (hst : s ≤ t)
    (htT : t ≤ T) (k : Index n) :
    (∫ ω in E, (power k (Y t ω) : ℂ) ∂tilted P B u x Y T) =
      transformed P B u x Y E k t := by
  have ht := hs.trans hst
  have hm := ℱ.mono (Real.toNNReal_mono hst) _ he
  rw [p.transformed_eq k ht E]
  apply p.average ht htT hm
  have hy := p.radial t ht
  let _ := ℱ t.toNNReal
  unfold power
  fun_prop

end Model

end FlagAreas.Change
