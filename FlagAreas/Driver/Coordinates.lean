module

public import FlagAreas.Driver.Entries
public import FlagAreas.Driver.Independence
public import FlagAreas.Polar.Manuscript

/-! Explicit real and imaginary Brownian coordinates in §§3.2 and 3.3. -/

open Filter Topology MeasureTheory Set Matrix Complex ProbabilityTheory FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {Ω : Type*} {B : Noise n Ω}

theorem matrixEntry_eq (B : Noise n Ω) (t : ℝ) (x : Ω) (i j : Fin n) :
    matrixEntry B t x i j = combine (fun k l => B k l t x) i j := by
  simp only [matrixEntry,combine,Matrix.sum_apply,Matrix.smul_apply]

theorem matrixEntry_swap (B : Noise n Ω) (t : ℝ) (x : Ω) (i j : Fin n) :
    matrixEntry B t x j i = -conj (matrixEntry B t x i j) := by
  rw [matrixEntry_eq,matrixEntry_eq]
  exact (combine_skew _).entry i j

theorem matrixEntry_upper (B : Noise n Ω) (t : ℝ) (x : Ω) {i j : Fin n} (h : i < j) :
    matrixEntry B t x i j = ↑(B i j t x) + ↑(B j i t x) * I := by
  let a := fun k l => B k l t x
  have H := metric_combine_direction a i j
  have G := metric_combine_direction a j i
  rw [direction,ite_eq_left h,metric_real (combine_skew _)] at H
  rw [direction,ite_eq_right (not_lt.mpr h.le),ite_eq_left h,metric_imag (combine_skew _)] at G
  have e := (combine_skew a).entry i j
  rw [e,neg_im,conj_im,neg_neg] at G
  rw [matrixEntry_eq]
  exact (re_add_im _).symm.trans (by rw [H,G])

theorem matrixEntry_diag (B : Noise n Ω) (t : ℝ) (x : Ω) (i : Fin n) :
    matrixEntry B t x i i = ↑(Real.sqrt 2 * B i i t x) * I := by
  let a := fun k l => B k l t x
  have H := metric_combine_direction a i i
  simp only [direction,lt_self_iff_false,ite_false,metric_vertical] at H
  have h := congrArg Complex.re ((combine_skew a).entry i i)
  simp only [neg_re,conj_re] at h
  rw [matrixEntry_eq]
  change combine a i i = ↑(Real.sqrt 2 * a i i) * I
  apply Complex.ext
  · simp only [mul_re,ofReal_re,I_re,ofReal_im,I_im]
    linarith
  · simp only [mul_im,ofReal_re,I_re,ofReal_im,I_im]
    rw [← H]
    nlinarith [congrArg (fun y => (combine a i i).im * y) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]

variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m}

abbrev Upper (n : ℕ) := {i : Axes n // i.1 < i.2}

theorem Brownian.upper (h : Brownian P ℱ B (off n)) :
    iIndepFun (fun i : Upper n => path B i.val) P ∧
    ∀ i : Upper n, IsBrownianReal (component B i.val) P := by
  refine ⟨h.independent.precomp Subtype.val_injective,fun i => h.standard _ ?_⟩
  simp [off,i.property.ne]

theorem Brownian.full (h : Brownian P ℱ B 1) :
    iIndepFun (path B) P ∧ ∀ i, IsBrownianReal (component B i) P :=
  ⟨h.independent, fun i => h.standard i rfl⟩

end FlagAreas.Driver
