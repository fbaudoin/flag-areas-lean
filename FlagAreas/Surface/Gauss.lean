module

public import FlagAreas.Pinned.Main
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Gaussian integrals of powers of the squared moduli, in product coordinates. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Surface

variable {n : ℕ} {u : Coord n} {μ : Measure (Coord n)}

abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev Sphere (n : ℕ) := Metric.sphere (0 : E n) 1

def row (x : E n) : Row n := WithLp.ofLp x

theorem row_cont : Continuous (row (n := n)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℂ)).continuous

theorem dim : Module.finrank ℝ (E n) = 2*n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex]
  simp [E]

def integrand (u : Coord n) (x : E n) := mon u (masses (row x)) * exp (-‖x‖^2)

def one (a : ℝ) (z : ℂ) := (‖z‖^2)^a * exp (-‖z‖^2)

theorem one_integral {a : ℝ} (ha : 0 ≤ a) :
    ∫ z : ℂ, one a z = π * Real.Gamma (1+a) := by
  have H := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := 2*a)
    (by norm_num) (by linarith)
  rw [show (2*a+2)/2 = 1+a by ring,show 2*π/2 = π by ring] at H
  refine Eq.trans (integral_congr_ae ?_) H
  filter_upwards with z
  rw [one,Real.rpow_two,show (2:ℝ)*a = ↑(2:ℕ)*a by norm_num,
    Real.rpow_natCast_mul (norm_nonneg _) 2]

theorem integrand_prod (u : Coord n) (x : E n) :
    integrand u x = ∏ j, one (u j) (row x j) := by
  simp only [one,integrand,mon,masses,Finset.prod_mul_distrib,← Real.exp_sum,
    Finset.sum_neg_distrib,PiLp.norm_sq_eq_of_L2,row]

theorem product_integral (hu : ∀ i, 0 ≤ u i) :
    ∫ z : Row n, ∏ i, one (u i) (z i) = π^n * ∏ i, Gamma (1+u i) := by
  rw [show (volume : Measure (Row n)) = Measure.pi (fun _ : Fin n => (volume : Measure ℂ)) from rfl,
    integral_fintype_prod_eq_prod (f := fun i z => one (u i) z)]
  simp_rw [fun i => one_integral (hu i),Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]

instance : ((volume : Measure (E n)).map row).IsAddHaarMeasure :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℂ)).isAddHaarMeasure_map volume

def scale (n : ℕ) := Measure.addHaarScalarFactor
    ((volume : Measure (E n)).map row) (volume : Measure (Row n))

theorem scale_pos (n : ℕ) : 0 < (scale n : ℝ) :=
  NNReal.coe_pos.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ((volume : Measure (E n)).map row) volume)

theorem gaussian (hu : ∀ i, 0 ≤ u i) :
    ∫ x : E n, integrand u x = (scale n : ℝ) * (π^n * ∏ i, Gamma (1+u i)) := by
  let f (z : Row n) := ∏ i, one (u i) (z i)
  have hm : Measurable f := by unfold f one;fun_prop
  simp_rw [integrand_prod]
  change (∫ x : E n, f (row x)) = _
  rw [← integral_map row_cont.measurable.aemeasurable hm.aestronglyMeasurable,
    Measure.isAddLeftInvariant_eq_smul ((volume : Measure (E n)).map row) (volume : Measure (Row n)),
    integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul]
  unfold f
  rw [product_integral hu]
  rfl

end FlagAreas.Surface
