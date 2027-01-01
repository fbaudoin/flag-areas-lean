module

public import FlagAreas.Inversion.Limit
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Testing the Gaussian approximation on compactly supported continuous functions. -/

open Filter Topology MeasureTheory Complex Real Module
open scoped FourierTransform RealInnerProductSpace

@[expose] public noncomputable section

namespace FlagAreas.Inversion

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] {μ : Measure V}
    {c : ℝ}

abbrev Test (V : Type*) [TopologicalSpace V] := CompactlySupportedContinuousMap V ℝ

def avg (f : Test V) (c : ℝ) (x : V) := ∫ y, heat c (y-x) * f y

theorem avg_limit (f : Test V) (x : V) : Tendsto (fun c => avg f c x) atTop (𝓝 (f x)) := by
  have H := Real.tendsto_integral_gaussian_smul' (v := x) (f := fun z => (f z : ℂ))
    f.integrable.ofReal (by fun_prop)
  have he := Complex.continuous_re.continuousAt.tendsto.comp H
  rw [Complex.ofReal_re] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with c hc
  change _ = ∫ y, heat c (y-x) * f y
  simp only [Function.comp_apply,← heat_complex hc,smul_eq_mul]
  simp only [← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_re]
  apply integral_congr_ae
  filter_upwards with y
  rw [heat,heat,norm_sub_rev x]

theorem avg_bound (f : Test V) (hc : 0 < c) (x : V) :
    ‖avg f c x‖ ≤ ‖f.toBoundedContinuousFunction‖ := by
  let B := ‖f.toBoundedContinuousFunction‖
  have hm : (∫ y, heat c (y-x)) = 1 :=
    (integral_sub_right_eq_self (heat c) x).trans (heat_mass hc)
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ y, heat c (y-x) * B := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi.mul_const B)
      filter_upwards with y
      rw [norm_mul,Real.norm_of_nonneg (heat_nonneg hc _)]
      exact mul_le_mul_of_nonneg_left (f.toBoundedContinuousFunction.norm_coe_le_norm y)
        (heat_nonneg hc _)
    _ = _ := by rw [integral_mul_const,hm,one_mul]

variable [IsProbabilityMeasure μ]

theorem avg_swap (f : Test V) (μ : Measure V) [IsProbabilityMeasure μ] (hc : 0 < c) :
    (∫ x, avg f c x ∂μ) = ∫ y, smooth μ c y * f y := by
  let B := (π*c) ^ (finrank ℝ V / 2 : ℝ)
  let F (z : V × V) := heat c (z.2-z.1) * f z.2
  have hi : Integrable F (μ.prod volume) := by
    refine ((f.integrable (μ := volume)).norm.comp_snd (μ := μ) |>.const_mul B).mono'
      (show Continuous F by unfold F heat; fun_prop).aestronglyMeasurable ?_
    filter_upwards with z
    unfold F
    rw [norm_mul,Real.norm_of_nonneg (heat_nonneg hc _)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    apply mul_le_of_le_one_right (by positivity)
    rw [Real.exp_le_one_iff,neg_mul]
    exact neg_nonpos.mpr (by positivity)
  unfold avg
  rw [integral_integral_swap (f := fun x y => heat c (y-x) * f y) hi]
  simp_rw [integral_mul_const,smooth]


theorem test_eq (hi : Integrable (fun u => charFun μ (scale u))) (f : Test V) :
    (∫ x, f x ∂μ) = ∫ y, inverse (charFun μ) y * f y := by
  have H : Tendsto (fun c => ∫ x, avg f c x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => ‖f.toBoundedContinuousFunction‖) ?_ ?_ (integrable_const _) ?_
    · filter_upwards with c
      have hc : Continuous (fun z : V × V => heat c (z.2-z.1) * f z.2) := by
        unfold heat
        fun_prop
      exact (hc.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with c hc
      exact ae_of_all _ (avg_bound f hc)
    · exact ae_of_all _ (avg_limit f)
  let C := ∫ u, ‖charFun μ (scale u)‖
  have K : Tendsto (fun c => ∫ y, smooth μ c y * f y) atTop
      (𝓝 (∫ y, inverse (charFun μ) y * f y)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => C * ‖f y‖) ?_ ?_ (f.integrable.norm.const_mul C) ?_
    · filter_upwards with c
      have hc : Continuous (fun z : V × V => heat c (z.1-z.2)) := by unfold heat; fun_prop
      exact ((hc.stronglyMeasurable.integral_prod_right' (ν := μ)).mul
        f.continuous.stronglyMeasurable).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with c hc
      filter_upwards with y
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (smooth_bound hi hc y) (norm_nonneg _)
    · exact ae_of_all _ fun y => (smooth_limit hi y).mul_const (f y)
  exact tendsto_nhds_unique (H.congr' ((eventually_gt_atTop 0).mono
    fun _ hc => avg_swap f μ hc)) K


/-- Fourier inversion for a probability measure. The scaling by −2π
is absorbed in the argument of the characteristic function. -/
theorem density (hi : Integrable (fun u => charFun μ (scale u))) :
    μ = volume.withDensity (fun x => ENNReal.ofReal (inverse (charFun μ) x)) := by
  let g := inverse (charFun μ)
  have hc : Continuous g := inverse_cont hi
  have hn : ∀ x, 0 ≤ g x := inverse_nonneg hi
  let ν : Measure V := volume.withDensity (fun x => ENNReal.ofReal (g x))
  have : IsFiniteMeasureOnCompacts ν := by
    constructor
    intro K hK
    unfold ν
    rw [withDensity_apply _ hK.measurableSet,
      ← ofReal_integral_eq_lintegral_ofReal (hc.continuousOn.integrableOn_compact hK)
        (ae_of_all _ hn)]
    exact ENNReal.ofReal_lt_top
  change μ = ν
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [test_eq hi f]
  unfold ν
  rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
  rfl

end FlagAreas.Inversion
