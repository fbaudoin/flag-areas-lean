module

public import FlagAreas.Change.Transform
public import FlagAreas.Spectral.Closed

/-! Jacobi moments as measurable functions of the initial state. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Gaussian
open FlagAreas.Geometry FlagAreas.Endpoint FlagAreas.Patching
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Change

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t T : ℝ} {Y : ℝ → Ω → Coord n}
    {u x : Coord n} {B : Cov n} {E : Set Ω} {k : Index n}

open Dirichlet Spectral
variable {μ : Measure (Coord n)} {X : Ω → Coord n}

def flow (μ : Measure (Coord n)) (u x : Coord n) (k : Index n) (t : ℝ) : ℂ :=
  if 0 < t then ↑(∫ y, transition u x y t * power k y ∂law u μ) else ↑(power k x)

theorem flow_start (μ : Measure (Coord n)) (u x : Coord n) (k : Index n) :
    flow μ u x k 0 = ↑(power k x) := ite_eq_right (lt_irrefl _)

theorem flow_eq (ref : Reference μ) {Q : ℝ → ProbabilityMeasure (Coord n)}
    (h : JacobiLaw u x Q) (hn : 0 < n) (hx : Simplex x) (ht : 0 ≤ t) (k : Index n) :
    flow μ u x k t = moments Q k t := by
  rcases ht.eq_or_lt with he|ht
  · subst t
    rw [flow_start,h.recurrence.start]
  rw [flow,ite_eq_left ht,moments,integrate ref h hn hx ht]

theorem flow_jacobi (ref : Reference μ) (hn : 2 ≤ n) (hx : inside x) (u : Coord n) :
    Jacobi u x (flow μ u x) := by
  obtain ⟨Q,h⟩ := Berger.jacobi_exists hn hx u
  exact h.recurrence.congr fun _ ht => flow_eq ref h (by omega) hx.simplex ht

theorem flow_bound (ref : Reference μ) (hn : 2 ≤ n) (hx : inside x)
    (u : Coord n) (k : Index n) (ht : 0 ≤ t) : ‖flow μ u x k t‖ ≤ 1 := by
  obtain ⟨Q,h⟩ := Berger.jacobi_exists hn hx u
  rw [flow_eq ref h (by omega) hx.simplex ht,moments,Complex.norm_real]
  have H := norm_integral_le_of_norm_le_const (μ := (Q t : Measure (Coord n)))
    (f := power k) (C := 1) ((h.support t ht).mono fun y hy => by
      rw [Real.norm_of_nonneg (power_bound y k hy).1];exact (power_bound y k hy).2)
  simpa using H

theorem flow_meas (ref : Reference μ) (hn : 0 < n)
    (u : Coord n) (k : Index n) (t : ℝ) : Measurable (fun x => flow μ u x k t) := by
  have := ref.probability u hn
  by_cases ht : 0 < t
  · simp only [flow,ite_eq_left ht]
    have hm : Measurable (fun p : Coord n × Coord n => transition u p.1 p.2 t * power k p.2) :=
      (trans_meas hn u t).mul (by unfold power;fun_prop)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable.complex_ofReal
  simp only [flow,ite_eq_right ht,power]
  fun_prop

def majorant (u : Coord n) (k : Index n) :=
  (∑ i, ‖(↑(Endpoint.gain u k i):ℂ)‖) + ‖(↑(0 + loss u (degree k)):ℂ)‖

theorem flow_rhs_bound (ref : Reference μ) (hn : 2 ≤ n) (hx : inside x)
    (u : Coord n) (k : Index n) (ht : 0 ≤ t) :
    ‖rhs u 0 (flow μ u x) k t‖ ≤ majorant u k := by
  have he (l : Index n) (a : ℂ) : ‖flow μ u x l t * a‖ ≤ ‖a‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (flow_bound ref hn hx u l ht)
  unfold rhs
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => he _ _)) (he _ _))

theorem flow_rhs_meas (ref : Reference μ) (hn : 0 < n)
    (u : Coord n) (k : Index n) (t : ℝ) :
    Measurable (fun x => rhs u 0 (flow μ u x) k t) :=
  (Finset.measurable_sum _ fun _ _ => (flow_meas ref hn u _ t).mul_const _).sub
    ((flow_meas ref hn u k t).mul_const _)

end FlagAreas.Change
