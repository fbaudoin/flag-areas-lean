module

public import FlagAreas.Scaling.Deficit

/-! Asymptotic independence from moving past observations. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Endpoint FlagAreas.Gaussian
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Scaling

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t : ℝ} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}
    {B : Cov n} {S T : ℝ≥0} {f : Ω → ℂ} {u : Coord n} {b : ℝ}
    [IsProbabilityMeasure P]

variable {a c : ℝ≥0}

def factor (u : State n) (a c : ℝ≥0) : ℂ :=
  ↑(limitValue (((c : ℝ) - a) • u : State n))

theorem decay_limit (B : Cov n) (u : State n) (hac : a ≤ c) :
    Tendsto (fun t => (↑(decay B u t ((clock c t : ℝ) - clock a t)) : ℂ))
      atTop (𝓝 (factor u a c)) := by
  let L := -((n:ℝ)-1) * ∑ j, |u j|
  have hz (x : ℝ) : Tendsto (fun t : ℝ => x / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have H := (((hz (crossTerm u / 2)).const_sub L).add (hz (-quadratic B u))).mul_const
    ((c:ℝ) - a)
  have he : factor u a c = (↑(Real.exp ((L - 0 + 0) * ((c:ℝ)-a))) : ℂ) := by
    simp only [factor,limitValue,PiLp.smul_apply,smul_eq_mul,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ c from hac)),← Finset.mul_sum,L]
    ring_nf
  rw [he]
  apply (Real.continuous_exp.continuousAt.tendsto.comp H).ofReal.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Function.comp_apply,decay,clock_eq _ ht.le,← sub_mul]
  congr 2
  rw [show -(rate (fun j => u j / t) + quadratic B (fun j => u j / t)) *
        (((c:ℝ)-a)*t) =
      (-rate (fun j => u j / t) * t + -quadratic B (fun j => u j / t) * t) * ((c:ℝ)-a)
        by ring,scaling u ht,quadratic_scale]
  unfold L
  field_simp

def step (A : ℝ → Ω → State n) (u : State n) (a c : ℝ≥0) (t : ℝ) (ω : Ω) :=
  wave u t (A (clock c t) ω - A (clock a t) ω)

omit [IsProbabilityMeasure P] in
theorem Model.step_meas (h : Model P ℱ Y A B) (u : State n) (hac : a ≤ c) (t : ℝ) :
    Measurable[ℱ (clock c t)] (step A u a c t) := by
  have hc : Continuous (wave u t) := by unfold wave; fun_prop
  exact hc.measurable.comp ((h.adapted _).sub
    ((h.adapted _).mono (ℱ.mono (clock_mono t hac)) le_rfl))

theorem Model.split (h : Model P ℱ Y A B) (u : State n) (hac : a ≤ c)
    {F : ℝ → Ω → ℂ} {z : ℂ} (hf : ∀ t, Measurable[ℱ (clock a t)] (F t))
    (hb : ∀ t ω, ‖F t ω‖ = 1)
    (hl : Tendsto (fun t => ∫ ω, F t ω ∂P) atTop (𝓝 z)) :
    Tendsto (fun t => ∫ ω, F t ω * step A u a c t ω ∂P) atTop (𝓝 (z * factor u a c)) := by
  let D (t : ℝ) : ℂ := ↑(decay B u t ((clock c t : ℝ) - clock a t))
  have hd : Tendsto D atTop (𝓝 (factor u a c)) := decay_limit B u hac
  have H := ((h.error_zero u c).add ((h.error_zero u a).mul hd.norm)).add
    ((hl.mul hd).dist (tendsto_const_nhds (x := z * factor u a c)))
  simp only [zero_mul,add_zero,dist_self] at H
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [H.eventually (gt_mem_nhds hε),eventually_gt_atTop (0:ℝ)] with t he ht
  have L := h.weighted u ht (hf t) (hb t) (clock_mono t hac)
  have h₁ := h.drop u a ht ((hf t).mono (ℱ.le _) le_rfl) (hb t)
  have h₂ := h.drop u c ht (((hf t).mono (ℱ.le _) le_rfl).mul
    ((h.step_meas u hac t).mono (ℱ.le _) le_rfl)) (fun ω => by simp [step,hb,wave_unit])
  refine lt_of_le_of_lt (dist_triangle _ ((∫ ω, F t ω ∂P) * D t) _) ?_
  apply lt_of_le_of_lt _ he
  apply add_le_add_left
  rw [dist_comm] at h₂
  refine (dist_triangle _ _ _).trans (add_le_add h₂ ?_)
  change dist (∫ ω, ↑(terminalWeight u t (Y (clock c t) ω)) *
    (F t ω * wave u t (A (clock c t) ω - A (clock a t) ω)) ∂P) _ ≤ _
  rw [L]
  change dist (_ * D t) (_ * D t) ≤ _
  rw [dist_eq_norm,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (by rwa [← dist_eq_norm]) (norm_nonneg _)

end FlagAreas.Scaling
