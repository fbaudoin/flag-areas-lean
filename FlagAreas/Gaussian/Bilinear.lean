module

public import FlagAreas.Gaussian.Fourier
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! Identification of a possibly singular centered Gaussian law. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching FlagAreas.Geometry FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t : ℝ} {Y A : ℝ → Ω → Coord n}
    {D : Directions n} {B : Cov n} {r : Fin n} {V : Frame n} {U : ℝ → Ω → Frame n}

open ProbabilityTheory

def form (B : Cov n) : State n →L[ℝ] State n →L[ℝ] ℝ :=
  ∑ i, ∑ j, B i j • (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj j)

theorem form_apply (B : Cov n) (x y : State n) :
    form B x y = ∑ i, ∑ j, B i j * (x i * y j) := by
  simp [form]

theorem form_symm (h : ∀ i j, B i j = B j i) (x y : State n) :
    form B x y = form B y x := by
  rw [form_apply,form_apply,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h j i,mul_comm (x j)]

def Centered (μ : Measure (State n)) (B : Cov n) : Prop :=
  IsGaussian μ ∧ (∫ x, x ∂μ) = 0 ∧ covarianceBilin μ = form B

theorem centered_of_charFun {μ : Measure (State n)} [IsProbabilityMeasure μ]
    (hs : ∀ i j, B i j = B j i)
    (h : ∀ u : State n, charFun μ u = (Real.exp (-(quadratic B u / 2)) : ℂ)) :
    Centered μ B := by
  have hp : (form B).toBilinForm.IsPosSemidef := by
    refine ⟨⟨fun x y => form_symm hs x y⟩,⟨fun x => ?_⟩⟩
    change 0 ≤ form B x x
    rw [form_apply]
    have H := norm_charFun_le_one (μ := μ) x
    rw [h,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      Real.exp_le_one_iff] at H
    change 0 ≤ quadratic B x
    linarith
  have H (u : State n) : charFun μ u =
      Complex.exp (↑(inner ℝ u (0 : State n)) * Complex.I - ↑(form B u u) / 2) := by
    rw [h,form_apply]
    simp [quadratic,Complex.ofReal_exp]
  have E := gaussian_charFun_congr 0 (form B) hp H
  exact ⟨isGaussian_iff_gaussian_charFun.mpr ⟨0,form B,hp,H⟩,E.1.symm,E.2.symm⟩

theorem simultaneous [IsProbabilityMeasure P] {K : Ω → Measure (State n)}
    [∀ x, IsProbabilityMeasure (K x)] {C : Ω → Cov n} (hs : ∀ x i j, C x i j = C x j i)
    (h : ∀ u : State n, ∀ᵐ x ∂P, charFun (K x) u = (Real.exp (-(quadratic (C x) u / 2)) : ℂ)) :
    ∀ᵐ x ∂P, Centered (K x) (C x) := by
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq (State n)
  filter_upwards [ae_all_iff.mpr (fun k => h (d k))] with x hx
  have hc : Continuous (fun u : State n => (Real.exp (-(quadratic (C x) u / 2)) : ℂ)) := by
    unfold quadratic
    fun_prop
  exact centered_of_charFun (hs x) (congrFun (hd.equalizer (by fun_prop) hc (funext hx)))

end FlagAreas.Gaussian
