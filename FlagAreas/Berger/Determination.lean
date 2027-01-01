module

public import FlagAreas.Berger.Evolution
public import Mathlib.Analysis.RCLike.Extend

/-! Compactly supported complex mixed moments determine a sphere law. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Berger

variable {n : ℕ}

variable {μ ν : Measure (Row n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem sphere_int (h : ∀ᵐ z ∂μ, OnSphere z) {f : Row n → ℂ} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨C,hC⟩ := sphere_compact.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.measurable.aestronglyMeasurable (h.mono fun z hz => hC z hz)

def argF (L : Form n) (z : Row n) := (I/2) * (L z + conj (L z))

theorem arg_moments (h : ∀ᵐ z ∂μ, OnSphere z) (g : ∀ᵐ z ∂ν, OnSphere z) (L : Form n)
    (he : ∀ p q, (∫ z, test L p q z ∂μ) = ∫ z, test L p q z ∂ν) (d : ℕ) :
    (∫ z, argF L z ^ d ∂μ) = ∫ z, argF L z ^ d ∂ν := by
  have H (ρ : Measure (Row n)) [IsFiniteMeasure ρ] (hr : ∀ᵐ z ∂ρ, OnSphere z) :
      (∫ z, argF L z ^ d ∂ρ) = (I/2)^d * ∑ j ∈ Finset.range (d+1),
        (∫ z, test L j (d-j) z ∂ρ) * (d.choose j : ℂ) := by
    simp only [argF,mul_pow,add_pow,integral_const_mul]
    erw [integral_finsetSum _ (fun j _ =>
      (sphere_int hr (test_smooth L j (d-j)).continuous).mul_const (d.choose j : ℂ))]
    simp only [test,integral_mul_const]
  rw [H _ h,H _ g]
  simp_rw [he]

theorem arg_exp (h : ∀ᵐ z ∂μ, OnSphere z) (L : Form n) :
    Tendsto (fun m => ∑ j ∈ Finset.range m, (∫ z, argF L z ^ j ∂μ) / (j.factorial:ℂ))
      atTop (𝓝 (∫ z, cexp (argF L z) ∂μ)) := by
  have hc : Continuous (argF L) := by unfold argF; fun_prop
  obtain ⟨C,hC⟩ := sphere_compact.exists_bound_of_continuousOn hc.continuousOn
  let R := max C 0
  let F (d : ℕ) (z : Row n) := argF L z ^ d / (d.factorial:ℂ)
  have hi (d : ℕ) : Integrable (F d) μ := sphere_int h ((hc.pow d).div_const _)
  have H (m : ℕ) : (∑ j ∈ Finset.range m, (∫ z, argF L z ^ j ∂μ) / (j.factorial:ℂ)) =
      ∫ z, ∑ j ∈ Finset.range m, F j z ∂μ := by
    rw [integral_finsetSum _ (fun j _ => hi j)]
    simp only [F,integral_div]
  simp_rw [H]
  apply tendsto_integral_of_dominated_convergence (fun _ => NormedSpace.exp R)
  · exact fun m => (integrable_finsetSum _ (fun j _ => hi j)).aestronglyMeasurable
  · exact integrable_const _
  · intro m
    filter_upwards [h] with z hz
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
      (((NormedSpace.expSeries_div_hasSum_exp R).summable.sum_le_tsum _ (fun j _ => ?_)).trans_eq
        (NormedSpace.expSeries_div_hasSum_exp R).tsum_eq))
    · intro j _
      simp only [F,norm_div,norm_pow,Complex.norm_natCast]
      gcongr
      exact (hC z hz).trans (le_max_left _ _)
    · unfold R; positivity
  · filter_upwards with z
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (argF L z)).tendsto_sum_nat

theorem sphere_ext (h : ∀ᵐ z ∂μ, OnSphere z) (g : ∀ᵐ z ∂ν, OnSphere z)
    (he : ∀ (L : Form n) p q, (∫ z, test L p q z ∂μ) = ∫ z, test L p q z ∂ν) :
    μ = ν := by
  apply Measure.ext_of_charFunDual
  funext K
  let L : Form n := K.extendRCLike
  have H := arg_exp h L
  simp_rw [arg_moments h g L (he L)] at H
  have E := tendsto_nhds_unique H (arg_exp g L)
  have e (z : Row n) : argF L z = (K z : ℂ) * I := by
    have hr : (L z).re = K z := StrongDual.re_extendRCLike_apply (𝕜 := ℂ) K z
    rw [argF,Complex.add_conj,hr]
    push_cast
    ring
  simp_rw [e] at E
  exact E

end FlagAreas.Berger
