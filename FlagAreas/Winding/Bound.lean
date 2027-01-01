module

public import FlagAreas.Winding.Average
public import FlagAreas.Gaussian.Law
public import FlagAreas.Berger.Wind

/-! Pathwise and endpoint Gaussian bounds for the winding characteristic function. -/

open Filter Topology MeasureTheory Set FlagAreas.Endpoint FlagAreas.Dirichlet
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Winding

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Coord n} {Z : Ω → State n} {x y : Coord n} {t b ε : ℝ}
    {ℱ : Filtration ℝ≥0 m} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n} {T : ℝ≥0}
    {F : State n → Coord n → ℂ}

open Geometry Gaussian

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem variance_bound (p : InteriorPaths P Y A)
    (hy : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → inside (Y t ω)) (b : ℝ) (T : ℝ≥0) (u : State n) :
    ∀ᵐ x ∂P, (T:ℝ) * Berger.floorRate b u ≤ quadratic (covariance (berger b) Y T x) u / 2 := by
  filter_upwards [integrated p (berger b) u T.val_nonneg,
    cost_cont p (berger b) u,hy] with ω hx hc hi
  erw [← hx]
  have H := intervalIntegral.integral_mono_on (μ := volume) T.val_nonneg
    (intervalIntegrable_const (c := Berger.floorRate b u))
    (hc.mono (Gaussian.cut le_rfl T.val_nonneg)).intervalIntegrable
    (fun s hs => Berger.potential_lower b u (hi s hs.1))
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using! H

def envelope (b t : ℝ) (u : State n) := Real.exp (-(t * Berger.floorRate b u))

theorem endpoint_bound (p : InteriorPaths P Y A) (obs : Patching.Observed ℱ Y)
    (hy : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → inside (Y t ω))
    (h : Formula (berger b) P Y A)
    (q : Transform P (Y T) (A T) F) (u : State n) (hy' : inside y) :
    ‖F u y‖ ≤ envelope b T u := by
  apply q.bound u hy'
  intro r _
  have hm := (history_le obs T).trans (ℱ.le T)
  have he : MeasurableSet[Gaussian.history Y T] (neighborhood (Y T) y r) :=
    past_meas Y T.val_nonneg le_rfl measurableSet_ball
  rw [← setIntegral_condExp hm (phase_int q.angle u) he]
  apply norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _)
  apply ae_restrict_of_ae
  filter_upwards [h T u,variance_bound p hy b T u] with x hx h'
  change ‖P[fun x => Complex.exp (↑(∑ j, A T x j * u j) * Complex.I) | Gaussian.history Y T] x‖ ≤ _
  rw [hx,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (neg_le_neg h')

end FlagAreas.Winding
