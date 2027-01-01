module

public import FlagAreas.Clock.Random

/-! The inverse clock is a stopping time in the radial filtration. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} {a r s t : ℝ}

namespace Driver

variable (h : Driver P B)
include h

theorem radius_cont (r a : ℝ) (ω : Ω) : Continuous (fun s => radius B r a s ω) :=
  continuous_exp.comp ((continuous_const.add
    ((h.cont ω).comp (show Continuous Real.toNNReal by fun_prop))).add
      (continuous_const.mul continuous_id))

theorem time_deriv (r a s : ℝ) (ω : Ω) :
    HasDerivAt (fun u => time B r a u ω) (radius B r a s ω ^ 2) s := by
  rw [radius_sq]
  exact elapsed_deriv (continuous_const.mul ((continuous_const.add
    ((h.cont ω).comp (show Continuous Real.toNNReal by fun_prop))).add
      (continuous_const.mul continuous_id))) s

theorem time_meas (r a : ℝ) (hs : 0 ≤ s) :
    Measurable[past B s.toNNReal] (time B r a s) := by
  let c (u : ℝ) := min u s
  have hc : Continuous c := continuous_id.min continuous_const
  have hm (u : ℝ) : Measurable[past B s.toNNReal] (B (c u).toNNReal) :=
    (past_obs B _).mono (past_mono B (Real.toNNReal_mono (min_le_right u s))) le_rfl
  have hr := h.radius_cont r a
  let _ := past B s.toNNReal
  let f (u : ℝ) (ω : Ω) := radius B r a (c u) ω ^ 2
  have H : Measurable (Function.uncurry f) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => ((hr ω).comp hc).pow 2)
      (fun u => (Real.continuous_exp.measurable.comp
        ((measurable_const.add (hm u)).add measurable_const)).pow_const 2)
  have he : time B r a s = fun ω => ∫ u in Ioc 0 s, f u ω := by
    funext ω
    rw [time,elapsed,intervalIntegral.integral_of_le hs]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu => by
      simp only [f,c,min_eq_left hu.2,radius_sq]
  rw [he]
  exact H.stronglyMeasurable.integral_prod_left'.measurable

theorem stopping (r : ℝ) (ha : 0 < a) (ht : 0 ≤ t) (s : ℝ) :
    MeasurableSet[past B s.toNNReal] {ω | clock B r a t ω ≤ s} := by
  rcases lt_or_ge s 0 with hs|hs
  · have he : {ω | clock B r a t ω ≤ s} = ∅ :=
      eq_empty_of_forall_notMem fun ω hw => hs.not_ge (((h.regular ha r ω).nonneg ht).trans hw)
    rw [he]
    let _ := past B s.toNNReal
    exact MeasurableSet.empty
  have he : {ω | clock B r a t ω ≤ s} = (time B r a s) ⁻¹' Ici t := by
    ext ω
    exact (h.regular ha r ω).le_iff ht
  rw [he]
  exact h.time_meas r a hs measurableSet_Ici

theorem clock_meas (r : ℝ) (ha : 0 < a) (ht : 0 ≤ t) :
    Measurable (clock B r a t) :=
  measurable_of_Iic fun s => past_le h.obs s.toNNReal _ (h.stopping r ha ht s)

theorem identity (r : ℝ) (ha : 0 < a) (ht : 0 ≤ t) (ω : Ω) :
    clock B r a t ω = ∫ s in (0:ℝ)..t, (radius B r a (clock B r a s ω) ω ^ 2)⁻¹ := by
  have H := h.regular ha r ω
  have hc : ContinuousOn (fun s => clock B r a s ω) (uIcc 0 t) :=
    fun s hs => (H.contAt (show 0 ≤ s by rw [uIcc_of_le ht] at hs;exact hs.1)).continuousWithinAt
  have hr := (h.radius_cont r a ω).comp_continuousOn hc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun s => (radius B r a (clock B r a s ω) ω ^ 2)⁻¹) (f := inverse (height B r a ω))
    (fun s hs => ?_) (((hr.pow 2).inv₀ (fun s _ => pow_ne_zero 2 (Real.exp_pos _).ne')).intervalIntegrable),
    H.zero,sub_zero]
  · rfl
  rw [radius_sq]
  rw [uIcc_of_le ht] at hs
  exact H.deriv hs.1

end Driver

end FlagAreas.Clock
