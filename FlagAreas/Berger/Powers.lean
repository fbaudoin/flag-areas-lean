module

public import FlagAreas.Berger.Sphere

/-! Complex powers of a linear observable diagonalize the phase rotation. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Berger

variable {n : ℕ}

abbrev Form (n : ℕ) := Row n →L[ℂ] ℂ

variable (L : Form n) (p q : ℕ) (z v : Row n)

def test (L : Form n) (p q : ℕ) (z : Row n) : ℂ :=
  (L z)^p * (conj (L z))^q

theorem test_smooth : ContDiff ℝ 2 (test L p q) := by
  have hc : ContDiff ℝ 2 L := (L.restrictScalars ℝ).contDiff
  exact (hc.pow p).mul ((Complex.conjCLE.contDiff.comp hc).pow q)

def grad (L : Form n) (p q : ℕ) (z v : Row n) : ℂ :=
  p * test L (p-1) q z * L v + q * test L p (q-1) z * conj (L v)

def quad (L : Form n) (p q : ℕ) (z v : Row n) : ℂ :=
  ↑p * ↑(p-1) * test L (p-2) q z * (L v)^2 +
  ↑q * ↑(q-1) * test L p (q-2) z * (conj (L v))^2 +
  2 * p * q * test L (p-1) (q-1) z * (L v * conj (L v))

theorem grad_eq : fderiv ℝ (test L p q) z v = grad L p q z v := by
  have ha : HasFDerivAt L (L.restrictScalars ℝ) z :=
    (L.restrictScalars ℝ).hasFDerivAt
  have hb : HasFDerivAt (fun y => conj (L y))
      (Complex.conjCLE.toContinuousLinearMap.comp (L.restrictScalars ℝ)) z :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z ha
  have H := (ha.pow p).fun_mul (hb.pow q)
  unfold test
  rw [H.fderiv]
  simp [grad,test,smul_eq_mul]
  ring

theorem line_deriv (s : ℝ) : HasDerivAt (fun t : ℝ => test L p q (z + t • v))
    (grad L p q (z + s • v) v) s := by
  have h : HasDerivAt (fun t : ℝ => z + t • v) v s := by
    simpa using ((hasDerivAt_id' s).smul_const v).const_add z
  rw [← grad_eq]
  exact ((test_smooth L p q).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h

theorem quad_eq : fderiv ℝ (fderiv ℝ (test L p q)) z v v = quad L p q z v := by
  have hj : Jet (fun s : ℝ => z + s • v) z v 0 := by
    have H (s : ℝ) : HasDerivAt (fun t : ℝ => z + t • v) v s := by
      simpa using ((hasDerivAt_id' s).smul_const v).const_add z
    refine ⟨by simp,.of_forall fun s => (H s).differentiableAt,H 0,?_⟩
    rw [show deriv (fun s : ℝ => z + s • v) = fun _ => v from funext fun s => (H s).deriv]
    exact hasDerivAt_const _ _
  have E := hj.compose_second (test_smooth L p q).contDiffAt
  rw [map_zero,add_zero] at E
  have H := (((line_deriv L (p-1) q z v 0).const_mul (p:ℂ)).mul_const (L v)).fun_add
    (((line_deriv L p (q-1) z v 0).const_mul (q:ℂ)).mul_const (conj (L v)))
  have he := funext fun s => (line_deriv L p q z v s).deriv
  rw [← E,he]
  unfold grad
  rw [H.deriv]
  simp only [zero_smul,add_zero,grad,quad, Nat.sub_sub]
  ring


def lengthSq (L : Form n) := ∑ j, L (Pi.single j 1) * conj (L (Pi.single j 1))

theorem test_trace :
    euclideanTrace (fderiv ℝ (fderiv ℝ (test L p q)) z) =
      lengthSq L * (4 * p * q * test L (p-1) (q-1) z) := by
  rw [euclideanTrace,lengthSq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  have he : (Pi.single j I : Row n) = I • Pi.single j (1:ℂ) := by
    funext l; by_cases h : l = j <;> simp [h]
  rw [he,quad_eq,quad_eq]
  simp only [quad,map_smul,smul_eq_mul,map_mul,conj_I]
  ring_nf
  simp [I_sq]
  ring

theorem radial_grad :
    fderiv ℝ (test L p q) z z = (p+q : ℂ) * test L p q z := by
  rw [grad_eq,grad]
  cases p <;> cases q <;> simp [test,pow_succ] <;> ring

theorem fall_two (a : ℂ) (k : ℕ) :
    (k:ℂ) * ↑(k-1) * a^(k-2) * a^2 = (k:ℂ) * (k-1 : ℂ) * a^k := by
  cases k with
  | zero => simp
  | succ k =>
    cases k <;> simp [pow_succ]; ring

theorem fall_one (a : ℂ) (k : ℕ) :
    (k:ℂ) * a^(k-1) * a = (k:ℂ) * a^k := by
  cases k <;> simp [pow_succ]; ring

theorem quad_smul (a : ℂ) :
    quad L p q z (a • z) = ((p:ℂ) * (p-1 : ℂ) * a^2 +
      (q:ℂ) * (q-1 : ℂ) * (conj a)^2 + 2 * p * q * a * conj a) * test L p q z := by
  simp only [quad,test,map_smul,smul_eq_mul,map_mul]
  linear_combination
    a^2 * (conj (L z))^q * fall_two (L z) p +
    (conj a)^2 * (L z)^p * fall_two (conj (L z)) q +
    2 * a * conj a * ((q:ℂ) * (conj (L z))^(q-1) * conj (L z)) * fall_one (L z) p +
    2 * a * conj a * ((p:ℂ) * (L z)^p) * fall_one (conj (L z)) q


theorem radius_quad :
    fderiv ℝ (fderiv ℝ (test L p q)) z z z =
      (p+q : ℂ) * (p+q-1 : ℂ) * test L p q z := by
  have H := quad_smul L p q z 1
  rw [one_smul,map_one] at H
  rw [quad_eq,H]
  ring

theorem phase_test :
    verticalSecond (test L p q) z = -((p-q : ℂ)^2) * test L p q z := by
  rw [verticalSecond,quad_eq,quad_smul,radial_grad,conj_I,neg_sq,I_sq]
  ring_nf
  simp [I_sq]

def decay (n : ℕ) (b : ℝ) (p q : ℕ) :=
  ((p+q : ℝ) * (p+q+2*n-2 : ℝ) + (b^2-1) * (p-q : ℝ)^2) / 2

def source (L : Form n) (p q : ℕ) := 2 * p * q * lengthSq L

theorem generator_test (b : ℝ) :
    generator b (test L p q) z =
      source L p q * test L (p-1) (q-1) z - ↑(decay n b p q) * test L p q z := by
  rw [generator,phase_test,round]
  simp only [test_trace,radius_quad,radial_grad,source,decay]
  push_cast
  ring

end FlagAreas.Berger
