module

public import FlagAreas.Gaussian.Bilinear
public import Mathlib.Probability.Kernel.CondDistrib

/-! Regular conditional law of the winding vector given all radial observations. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching FlagAreas.Geometry FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t : ℝ} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n} {Z : ℝ → Ω → ℂ}
    {D : Directions n} {B : Cov n} {r : Fin n} {V : Frame n} {U : ℝ → Ω → Frame n}
    {u : Coord n} {b : ℝ} {k : Index n}

open ProbabilityTheory

variable [IsProbabilityMeasure P]

def kernel (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℝ → Ω → Coord n)
    (A : ℝ → Ω → State n) (T : ℝ≥0) : @Kernel Ω (State n) (history Y T) _ :=
  @condDistrib Ω Ω (State n) _ _ _ m (history Y T) (A T) id P _

instance kernel_markov (T : ℝ≥0) : IsMarkovKernel (kernel P Y A T) := by
  unfold kernel
  infer_instance

theorem kernel_fourier (h : Formula B P Y A) (hy : Observed ℱ Y) (T : ℝ≥0)
    (ha : Measurable (A T)) (u : State n) :
    ∀ᵐ x ∂P, charFun (kernel P Y A T x) u =
      (Real.exp (-(quadratic (covariance B Y T x) u / 2)) : ℂ) := by
  let f (z : State n) := Complex.exp (↑(inner ℝ z u) * Complex.I)
  have hc : Continuous f := by unfold f; fun_prop
  have hi : Integrable (fun x => f (A T x)) P :=
    (integrable_const (1:ℝ)).mono' (hc.measurable.comp ha).aestronglyMeasurable
      (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have hid : @Measurable Ω Ω m (history Y T) id :=
    fun _ h => (history_le hy T).trans (ℱ.le T) _ h
  have H := condExp_ae_eq_integral_condDistrib hid ha.aemeasurable hc.stronglyMeasurable hi
  rw [MeasurableSpace.comap_id] at H
  have he : (fun x => f (A T x)) =
      (fun x => Complex.exp (↑(∑ j, A T x j * u j) * Complex.I)) := by
    funext x
    simp [f,PiLp.inner_apply,mul_comm]
  rw [he] at H
  filter_upwards [H.symm.trans (h T u)] with x hx
  rw [charFun_apply]
  exact hx

omit m in
theorem covariance_symm (h : ∀ i j, B i j = B j i)
    (Y : ℝ → Ω → Coord n) (t : ℝ) (x : Ω) (i j : Fin n) :
    covariance B Y t x i j = covariance B Y t x j i := by
  by_cases e : i = j
  · rw [e]
  simp [covariance,cov,jointData,e,Ne.symm e,h i j]

def Conditional (B : Cov n) (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ → Ω → Coord n) (A : ℝ → Ω → State n) : Prop :=
  ∀ T : ℝ≥0, ∀ᵐ x ∂P, Centered (kernel P Y A T x) (covariance B Y T x)

theorem Formula.conditional (h : Formula B P Y A) (hy : Observed ℱ Y)
    (ha : ∀ T : ℝ≥0, Measurable (A T)) (hs : ∀ i j, B i j = B j i) :
    Conditional B P Y A := by
  intro T
  let : ∀ x, IsProbabilityMeasure (kernel P Y A T x) :=
    (kernel_markov (P := P) (Y := Y) (A := A) T).isProbabilityMeasure
  exact simultaneous (K := fun x => kernel P Y A T x)
    (covariance_symm hs Y T) (kernel_fourier h hy T (ha T))

end FlagAreas.Gaussian
