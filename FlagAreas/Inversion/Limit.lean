module

public import FlagAreas.Inversion.Gaussian

/-! Bounded continuous density candidate and its Gaussian approximants. -/

open Filter Topology MeasureTheory Complex Real Module
open scoped FourierTransform RealInnerProductSpace

@[expose] public noncomputable section

namespace FlagAreas.Inversion

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] {μ : Measure V}
    {c : ℝ}

def inverse (φ : V → ℂ) (x : V) :=
  (∫ u, wave x u * φ (scale u)).re

def smooth (μ : Measure V) (c : ℝ) (x : V) :=
  ∫ y, heat c (x-y) ∂μ

theorem inverse_cont {φ : V → ℂ} (hi : Integrable (fun u => φ (scale u))) :
    Continuous (inverse φ) := by
  apply Complex.continuous_re.comp
  refine continuous_of_dominated (bound := fun u => ‖φ (scale u)‖)
    (F := fun x u => wave x u * φ (scale u)) ?_ ?_ hi.norm ?_
  · intro x
    exact (show Continuous (wave x) by unfold wave; fun_prop).aestronglyMeasurable.mul hi.1
  · intro x
    exact ae_of_all _ fun u => by simp [wave_norm]
  · exact ae_of_all _ fun u => by unfold wave; fun_prop

theorem inverse_bound (φ : V → ℂ) (x : V) :
    ‖inverse φ x‖ ≤ ∫ u, ‖φ (scale u)‖ := by
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_integral_le_integral_norm _).trans
  simp [wave_norm]

variable [IsProbabilityMeasure μ]

theorem smooth_limit (hi : Integrable (fun u => charFun μ (scale u))) (x : V) :
    Tendsto (fun c => smooth μ c x) atTop (𝓝 (inverse (charFun μ) x)) := by
  have H : Integrable (fun u => wave x u * charFun μ (scale u)) :=
    hi.norm.mono' ((show Continuous (wave x) by unfold wave; fun_prop).aestronglyMeasurable.mul
      hi.1) (ae_of_all _ fun u => by simp [wave_norm])
  refine (Complex.continuous_re.continuousAt.tendsto.comp
    (Real.tendsto_integral_cexp_sq_smul H)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with c hc
  change (∫ u, cutoff c u * (wave x u * charFun μ (scale u))).re = _
  rw [← heat_integral hc,integral_complex_ofReal,Complex.ofReal_re]
  rfl

theorem inverse_nonneg (hi : Integrable (fun u => charFun μ (scale u))) (x : V) :
    0 ≤ inverse (charFun μ) x := by
  apply ge_of_tendsto (smooth_limit hi x)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with c hc
  exact integral_nonneg (fun _ => heat_nonneg hc _)

theorem smooth_bound (hi : Integrable (fun u => charFun μ (scale u)))
    (hc : 0 < c) (x : V) :
    ‖smooth μ c x‖ ≤ ∫ u, ‖charFun μ (scale u)‖ := by
  rw [← Complex.norm_real,smooth,← integral_complex_ofReal,heat_integral hc]
  apply (norm_integral_le_integral_norm _).trans
  have H (v : V) : ‖cutoff c v‖ ≤ 1 := by
    have he : cutoff c v = ↑(Real.exp (-(c⁻¹ * ‖v‖^2))) := by
      simp [cutoff,Complex.ofReal_exp]
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  have E (u : V) : ‖cutoff c u * (wave x u * charFun μ (scale u))‖ ≤ ‖charFun μ (scale u)‖ := by
    rw [norm_mul,norm_mul,wave_norm,one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (H u)
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hi.norm (ae_of_all _ E)

end FlagAreas.Inversion
