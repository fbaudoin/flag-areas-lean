module

public import FlagAreas.NonExit

/-! Constant perturbations of the angular second-order coefficients. -/

open Filter Topology MeasureTheory Set Complex Function
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas

variable {n : ℕ}

/-- Coefficients added to the second derivatives, including the factor 1/2
when expressed in terms of covariance. -/
abbrev Angular (n : ℕ) := Fin n → Fin n → ℝ

def angularGenerator (B : Angular n) (f : Coord n → Coord n → ℂ) (x a : Coord n) : ℂ :=
  jointGenerator f x a + ∑ j, ∑ k, (B j k : ℂ) * D k (D j (f x)) a

def quadratic (B : Angular n) (v : Coord n) : ℝ :=
  ∑ j, ∑ k, B j k * (v j * v k)

theorem angular_mode (B : Angular n) (v x a : Coord n) (hx : ∀ j, 0 < x j) :
    angularGenerator B (mode v) x a =
      mode v x a * ↑(-(rate v + quadratic B v)) := by
  rw [angularGenerator, jointGenerator_mode v x a hx, neg_add, ofReal_add, mul_add]
  congr 1
  unfold quadratic
  simp_rw [← Finset.sum_neg_distrib, ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [angleDD]
  push_cast
  ring

theorem angular_radial (B : Angular n) (g : ℝ → ℝ) (j : Fin n) (x a : Coord n) :
    angularGenerator B (fun y _ => (g (y j) : ℂ)) x a =
      ↑(radialGenerator (n - 1 : ℝ) g (x j)) := by
  rw [angularGenerator, jointGenerator_radial]
  simp [D]

theorem quadratic_scale (B : Angular n) (v : Coord n) (t : ℝ) :
    quadratic B (fun j => v j / t) = quadratic B v / (t * t) := by
  simp_rw [quadratic, div_mul_div_comm, ← mul_div_assoc, Finset.sum_div]

/-- §5 adds independent rotations of variance rate 2 and a common
rotation correction of variance rate μ² − 2. -/
def berger (μ : ℝ) : Angular n :=
  fun j k => (if j = k then 1 else 0) + (μ ^ 2 - 2) / 2

theorem quadratic_berger (μ : ℝ) (u : Coord n) :
    quadratic (berger μ) u = (∑ j, u j ^ 2) + (μ ^ 2 - 2) / 2 * (∑ j, u j) ^ 2 := by
  simp only [quadratic, berger, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sq]
  rw [Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.mul_sum]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}

/-- Martingale problem with a fixed angular correction. Existence for a
specific B is a separate question. -/
def AngularProblem (B : Angular n) (P : Measure Ω) (ℱ : Filtration ℝ≥0 m)
    (Y : ℝ → Ω → Coord n) (A : ℝ → Ω → State n) : Prop :=
  ∀ f : Coord n → Coord n → ℂ,
    (∀ p : Coord n × Coord n, (∀ j, 0 < p.1 j) → ContDiffAt ℝ 2 (uncurry f) p) →
    LocalTest P ℱ (fun t ω => f (Y t ω) (A t ω))
      (fun t ω => angularGenerator B f (Y t ω) (A t ω))

theorem angular_zero : AngularProblem 0 P ℱ Y A ↔ JointProblem P ℱ Y A := by
  simp [AngularProblem, JointProblem, angularGenerator]

variable {B : Angular n}

theorem AngularProblem.radial (h : AngularProblem B P ℱ Y A)
    (j : Fin n) (g : ℝ → ℝ) (hg : ∀ s, 0 < s → ContDiffAt ℝ 2 g s) :
    LocalTest P ℱ (fun t ω => g (Y t ω j))
      (fun t ω => radialGenerator (n - 1 : ℝ) g (Y t ω j)) := by
  have H := h (fun y _ => (g (y j) : ℂ)) (by
    intro z hz
    have hc : ContDiffAt ℝ 2 (fun p : Coord n × Coord n => p.1 j) z := by fun_prop
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp z ((hg _ (hz j)).comp z hc))
  simp_rw [angular_radial] at H
  exact LocalTest.of_complex H

end FlagAreas
