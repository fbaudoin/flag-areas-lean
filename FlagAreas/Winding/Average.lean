module

public import FlagAreas.Berger.Variance

/-! Recovering a continuous version of a conditional characteristic function
from averages over shrinking radial balls. -/

open Filter Topology MeasureTheory Set FlagAreas.Endpoint FlagAreas.Dirichlet
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Winding

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Coord n} {Z : Ω → State n} {x y : Coord n} {t b ε : ℝ}

def neighborhood (X : Ω → Coord n) (y : Coord n) (ε : ℝ) :=
  X ⁻¹' Metric.ball y ε

def average (P : Measure Ω) (X : Ω → Coord n) (Z : Ω → State n)
    (ε : ℝ) (u : State n) (y : Coord n) :=
  (∫ x in neighborhood X y ε, phase u (Z x) ∂P) / (P.real (neighborhood X y ε) : ℂ)

theorem phase_meas (hz : Measurable Z) (u : State n) : Measurable (fun x => phase u (Z x)) := by
  unfold phase
  fun_prop

variable [IsProbabilityMeasure P]

theorem phase_int (hz : Measurable Z) (u : State n) :
    Integrable (fun x => phase u (Z x)) P :=
  (integrable_const (1:ℝ)).mono' (phase_meas hz u).aestronglyMeasurable
    (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

theorem average_meas (P : Measure Ω) [IsProbabilityMeasure P]
    (hx : Measurable X) (hz : Measurable Z) (ε : ℝ) :
    Measurable (fun z : State n × Coord n => average P X Z ε z.1 z.2) := by
  let S : Set ((State n × Coord n) × Ω) := {w | dist (X w.2) w.1.2 < ε}
  have hs : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  have H (f : State n → Ω → ℂ) (hf : Measurable (fun z : (State n × Coord n) × Ω =>
      f z.1.1 z.2)) : Measurable (fun z : State n × Coord n =>
        ∫ x in neighborhood X z.2 ε, f z.1 x ∂P) := by
    have h := (hf.indicator hs).stronglyMeasurable.integral_prod_right' (ν := P)
    have he (z : State n × Coord n) : (∫ x in neighborhood X z.2 ε, f z.1 x ∂P) =
        ∫ x, S.indicator (fun w => f w.1.1 w.2) (z,x) ∂P := by
      rw [← integral_indicator (show MeasurableSet (neighborhood X z.2 ε) from hx measurableSet_ball)]
      rfl
    simp_rw [he]
    exact h.measurable
  have hd := H (fun _ _ => 1) measurable_const
  simp only [setIntegral_const,Complex.real_smul,mul_one] at hd
  exact (H (fun u x => phase u (Z x)) (by unfold phase; fun_prop)).div hd

structure Transform (P : Measure Ω) (X : Ω → Coord n) (Z : Ω → State n)
    (F : State n → Coord n → ℂ) : Prop where
  radial : Measurable X
  angle : Measurable Z
  interior : ∀ᵐ ω ∂P, inside (X ω)
  support : ∀ y, inside y → ∀ ε, 0 < ε → 0 < P.real (neighborhood X y ε)
  cont : ∀ u, ContinuousOn (F u) {z | inside z}
  cond : ∀ u : State n, condExp (given X) P (fun x => phase u (Z x)) =ᵐ[P] fun x => F u (X x)

variable {F : State n → Coord n → ℂ}

theorem Transform.integral (p : Transform P X Z F) (u : State n) (y : Coord n) (ε : ℝ) :
    (∫ x in neighborhood X y ε, phase u (Z x) ∂P) =
      ∫ x in neighborhood X y ε, F u (X x) ∂P := by
  have H : Measurable[given X] X := Measurable.of_comap_le le_rfl
  have he : MeasurableSet[given X] (neighborhood X y ε) := H measurableSet_ball
  rw [← setIntegral_condExp p.radial.comap_le (phase_int p.angle u) he]
  exact integral_congr_ae (ae_restrict_of_ae (p.cond u))


theorem Transform.limit (p : Transform P X Z F) (u : State n) (hy : inside y) :
    Tendsto (fun r => average P X Z r u y) (𝓝[>] (0:ℝ)) (𝓝 (F u y)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp (p.cont u y hy) (ε/2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hδ)] with r hr hrd
  let S := neighborhood X y r
  have hr' : 0 < P.real S := p.support y hy r hr
  have hs : MeasurableSet S := p.radial measurableSet_ball
  have hi : Integrable (fun x => F u (X x)) P := integrable_condExp.congr (p.cond u)
  have he : average P X Z r u y - F u y =
      (∫ x in S, F u (X x) - F u y ∂P) / (P.real S : ℂ) := by
    rw [average,p.integral,integral_sub hi.restrict (integrable_const _),setIntegral_const,
      Complex.real_smul,sub_div,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr'.ne')]
  rw [dist_eq_norm,he,norm_div,Complex.norm_real,Real.norm_of_nonneg hr'.le]
  refine lt_of_le_of_lt ((div_le_iff₀ hr').mpr ?_) (half_lt_self hε)
  apply norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _)
  filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae p.interior] with x hx h'
  rw [← dist_eq_norm]
  exact (hd h' (lt_trans (show dist (X x) y < r from hx) hrd)).le

theorem Transform.bound (p : Transform P X Z F) (u : State n) (hy : inside y)
    {c : ℝ} (h : ∀ r, 0 < r →
      ‖∫ x in neighborhood X y r, phase u (Z x) ∂P‖ ≤ c * P.real (neighborhood X y r)) :
    ‖F u y‖ ≤ c := by
  apply le_of_tendsto (p.limit u hy).norm
  filter_upwards [self_mem_nhdsWithin] with r hr
  have H := p.support y hy r hr
  rw [average,norm_div,Complex.norm_real,Real.norm_of_nonneg H.le]
  exact (div_le_iff₀ H).mpr (h r hr)


def extend (F : State n → Coord n → ℂ) (z : State n × Coord n) :=
  {p : State n × Coord n | inside p.2}.indicator (fun p => F p.1 p.2) z

theorem extend_eq_of_inside (F : State n → Coord n → ℂ) (u : State n) (hy : inside y) :
    extend F (u,y) = F u y :=
  indicator_of_mem (show (u,y) ∈ {z : State n × Coord n | inside z.2} from hy) _

theorem Transform.meas (p : Transform P X Z F) : Measurable (extend F) := by
  let S := {z : State n × Coord n | inside z.2}
  have hs : MeasurableSet S := measurable_snd inside_meas
  apply measurable_of_tendsto_metrizable' (𝓝[>] (0:ℝ))
    (fun r => (average_meas P p.radial p.angle r).indicator hs)
  apply tendsto_pi_nhds.mpr
  intro z
  by_cases h : z ∈ S
  · simp only [indicator_of_mem h]
    rw [extend_eq_of_inside F z.1 (show inside z.2 from h)]
    exact p.limit z.1 h
  · change Tendsto _ _ (𝓝 (S.indicator (fun p => F p.1 p.2) z))
    simp only [indicator_of_notMem h]
    exact tendsto_const_nhds

theorem Transform.meas_freq (p : Transform P X Z F) (hy : inside y) :
    Measurable (fun u => F u y) := by
  simp_rw [← extend_eq_of_inside F _ hy]
  exact p.meas.comp (measurable_id.prodMk measurable_const)

end FlagAreas.Winding
