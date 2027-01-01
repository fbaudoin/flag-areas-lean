module

public import FlagAreas.Rotate.Freeze

/-! Exact Gaussian exponential tilting on one deterministic time step. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Girsanov

open Driver Rotate ProbabilityTheory

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {R : ℝ → Ω → Rotate.Vector n} {u : Rotate.Vector n}

open Complex

def cov (c : Rates n) (u v : Rotate.Vector n) :=
  ∑ i, (c i : ℝ) * u i * v i

def factor (c : Rates n) (h : ℝ) (u v z : Rotate.Vector n) :=
  (↑(Real.exp (dot v z - Rotate.rate c v * h)) : ℂ) * wave (dot u z - cov c u v * h)

def scalarFactor (q : ℝ≥0) (u v z : ℝ) :=
  cexp (Complex.ofReal (v*z - (q:ℝ)*v^2/2) + Complex.ofReal (u*z - (q:ℝ)*u*v) * I)

theorem scalar_integral (q : ℝ≥0) (u v : ℝ) :
    (∫ z, scalarFactor q u v z ∂gaussianReal 0 q) = cexp (-(q:ℂ)*u^2/2) := by
  let a := (v:ℂ) + ↑u*I
  let b := -(q:ℂ)*v^2/2 - q*u*v*I
  have he (z : ℝ) : scalarFactor q u v z = cexp b * cexp (a*z) := by
    rw [scalarFactor,← Complex.exp_add]
    unfold a b
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [integral_const_mul]
  change cexp b * complexMGF id (gaussianReal 0 q) a = _
  rw [complexMGF_id_gaussianReal,← Complex.exp_add]
  unfold a b
  simp only [ofReal_zero,mul_zero,zero_add,add_sq,mul_pow,I_sq]
  congr 1
  ring

theorem factor_prod (c : Rates n) (h : ℝ≥0) (u v z : Rotate.Vector n) :
    factor c h u v z = ∏ i, scalarFactor (c i * h) (u i) (v i) (z i) := by
  simp only [factor,scalarFactor,wave,ofReal_exp,← Complex.exp_add,← Complex.exp_sum]
  congr 1
  unfold dot Rotate.rate cov
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Complex.ofReal_sum,← Complex.ofReal_sum]
  congr 3 <;> simp only [Finset.sum_sub_distrib,NNReal.coe_mul,Finset.sum_div,Finset.sum_mul]
  all_goals
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem factor_integral (c : Rates n) (h : ℝ≥0) (u v : Rotate.Vector n) :
    (∫ z, factor c h u v z ∂gaussian c h) = ↑(Real.exp (-Rotate.rate c u * h)) := by
  simp_rw [factor_prod]
  rw [gaussian,integral_fintype_prod_eq_prod (fun i => scalarFactor (c i * h) (u i) (v i))]
  simp only [scalar_integral,← Complex.exp_sum,Complex.ofReal_exp]
  congr 1
  unfold Rotate.rate
  push_cast
  simp only [neg_mul,neg_div,Finset.sum_neg_distrib,Finset.sum_div,Finset.sum_mul]
  congr 2
  funext i
  ring

theorem factor_norm (c : Rates n) (h : ℝ) (u v z : Rotate.Vector n) :
    ‖factor c h u v z‖ = Real.exp (dot v z - Rotate.rate c v * h) := by
  rw [factor,norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

theorem factor_int (c : Rates n) (h : ℝ≥0) (u v : Rotate.Vector n) :
    Integrable (factor c h u v) (gaussian c h) := by
  by_contra e
  have K := factor_integral c h u v
  rw [integral_undef e] at K
  exact (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') K.symm

theorem norm_integral (c : Rates n) (h : ℝ≥0) (u v : Rotate.Vector n) :
    (∫ z, ‖factor c h u v z‖ ∂gaussian c h) = 1 := by
  have H := factor_integral c h 0 v
  simp only [factor,dot,Pi.zero_apply,zero_mul,Finset.sum_const_zero,cov,mul_zero,
    sub_zero,wave,ofReal_zero,Complex.exp_zero,mul_one,Rotate.rate,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,zero_div,neg_zero,Real.exp_zero,ofReal_one] at H
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa [factor_norm,dot,Rotate.rate] using H

end FlagAreas.Girsanov
