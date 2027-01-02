module

public import FlagAreas.Scaling.Mode

/-! Dropping the weights at both ends of a moving observation interval. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Endpoint FlagAreas.Gaussian
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Scaling

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t : ℝ} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}
    {B : Cov n} {S T : ℝ≥0} {f : Ω → ℂ} {u : Coord n} {b : ℝ}
    [IsProbabilityMeasure P]

def clock (a : ℝ≥0) (t : ℝ) : ℝ≥0 := a * t.toNNReal

theorem clock_eq (a : ℝ≥0) (ht : 0 ≤ t) : (clock a t : ℝ) = a * t := by
  simp [clock,Real.coe_toNNReal _ ht]

theorem clock_mono (t : ℝ) : Monotone (fun a => clock a t) :=
  fun _ _ h => mul_le_mul_of_nonneg_right h bot_le

def error (P : Measure Ω) (Y : ℝ → Ω → Coord n) (u : State n) (a : ℝ≥0) (t : ℝ) :=
  ∫ ω, 1 - terminalWeight u t (Y (clock a t) ω) ∂P

omit [IsProbabilityMeasure P] in
theorem Model.weights (h : Model P ℱ Y A B) (u : State n) (a : ℝ≥0) (ht : 0 < t) :
    Measurable (fun ω => terminalWeight u t (Y (clock a t) ω)) ∧
    ∀ᵐ ω ∂P, terminalWeight u t (Y (clock a t) ω) ∈ Icc (0:ℝ) 1 := by
  constructor
  · have hc : Continuous (terminalWeight u t) :=
      continuous_finsetProd _ fun j _ => (continuous_apply j).rpow_const
        (fun _ => Or.inr (by positivity))
    exact hc.measurable.comp (Measurable.of_eval (h.interior.radial _))
  filter_upwards [h.interior.paths] with ω hw
  have H := hw.2.2 _ (clock a t).coe_nonneg
  have hp (j : Fin n) : 0 ≤ Y (clock a t) ω j ^ (|u j| / 2 / t) :=
    Real.rpow_nonneg (H j).1.le _
  refine ⟨Finset.prod_nonneg (fun j _ => hp j),?_⟩
  exact (Finset.prod_le_prod₀ (fun j _ => hp j) (g := fun _ => (1 : ℝ)) (fun j _ =>
    Real.rpow_le_one (H j).1.le (H j).2 (by positivity))).trans_eq (by simp)

theorem Model.drop (h : Model P ℱ Y A B) (u : State n) (a : ℝ≥0) (ht : 0 < t)
    (hf : Measurable f) (hb : ∀ ω, ‖f ω‖ = 1) :
    dist (∫ ω, ↑(terminalWeight u t (Y (clock a t) ω)) * f ω ∂P)
      (∫ ω, f ω ∂P) ≤ error P Y u a t := by
  obtain ⟨hw,hb'⟩ := h.weights u a ht
  apply weight_error (.of_forall hb) (hb'.mono fun _ hw => hw.2)
  · exact (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (.of_forall fun ω => (hb ω).le)
  · apply (integrable_const (1:ℝ)).mono' ((hw.complex_ofReal.mul hf).aestronglyMeasurable)
    filter_upwards [hb'] with ω ho
    simpa only [Pi.mul_apply,norm_mul,hb,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ho.1] using ho.2
  apply (integrable_const (1:ℝ)).mono' ((measurable_const.sub hw).aestronglyMeasurable)
  filter_upwards [hb'] with ω ho
  simpa only [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ho.2)] using
    sub_le_self (1:ℝ) ho.1

theorem Model.error_zero (h : Model P ℱ Y A B) (u : State n) (a : ℝ≥0) :
    Tendsto (error P Y u a) atTop (𝓝 0) := by
  rcases a.coe_nonneg.eq_or_lt with ha|ha
  · have hz (t : ℝ) : (clock a t : ℝ) = 0 := by simp [clock,← ha]
    unfold error
    simp only [hz]
    rw [show (𝓝 (0:ℝ)) = 𝓝 (∫ _ω, (0:ℝ) ∂P) by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      ?_ ?_ (integrable_const _) ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hm := (h.weights u a ht).1
      simp only [hz] at hm
      exact (measurable_const.sub hm).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hb := (h.weights u a ht).2
      simp only [hz] at hb
      filter_upwards [hb] with ω hw
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hw.2)]
      exact sub_le_self _ hw.1
    filter_upwards [h.interior.paths] with ω hw
    simpa using (terminalWeight_tendsto (x := Y 0 ω)
      (fun j => (hw.2.2 0 le_rfl j).1) u).const_sub 1
  let v : Coord n := fun i => a * u i
  have H := deficit_tendsto h.interior.radial (fun s hs =>
    h.interior.paths.mono fun _ hw j => ⟨(hw.2.2 s hs.le j).1.le,(hw.2.2 s hs.le j).2⟩) h.avoid v
  apply (H.comp (tendsto_id.const_mul_atTop ha)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have he (j : Fin n) : |v j| / 2 / (a * t) = |u j| / 2 / t := by
    rw [show v j = a * u j from rfl,abs_mul,abs_of_pos ha]
    field_simp
  simp only [Function.comp_apply,id_eq,error,clock_eq _ ht.le,terminalWeight,he]

end FlagAreas.Scaling
