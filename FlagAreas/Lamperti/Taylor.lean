module

public import FlagAreas.Lamperti.Bound

/-! Rectangular Taylor sums and their flat Laplacians. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry FlagAreas.Clock
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Lamperti

open FlagAreas.Euclidean
open scoped ComplexConjugate

variable {n : ℕ} {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {B : ℝ≥0 → Γ → ℝ}
    {r t s a : ℝ} {z : Row n} {G : Ω → Pinned.Path n}

open Finset

def coeff (i : ℕ) := (Complex.I/2)^i / (i.factorial:ℂ)

def trunc (N : ℕ) (u : ℂ) := ∑ i ∈ range N, coeff i * u^i

def poly (N : ℕ) (L : Form n) (z : Row n) := trunc N (L z) * trunc N (conj (L z))

def wave (L : Form n) (z : Row n) := Complex.exp (argF L z)

def symbol (L : Form n) := -(lengthSq L / 2)

theorem coeff_next (i : ℕ) : coeff (i+1) * (i+1:ℂ) = coeff i * (Complex.I/2) := by
  rw [coeff,coeff,pow_succ,Nat.factorial_succ]
  push_cast
  have hn : (i:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  field_simp

theorem coeff_source (L : Form n) (i j : ℕ) :
    coeff (i+1) * coeff (j+1) * source L (i+1) (j+1) = symbol L * (coeff i * coeff j) := by
  unfold source symbol
  push_cast
  calc
    _ = 2 * (coeff (i+1) * (i+1:ℂ)) * (coeff (j+1) * (j+1:ℂ)) * lengthSq L := by ring
    _ = _ := by rw [coeff_next,coeff_next];linear_combination
                  (coeff i * coeff j * lengthSq L / 2) * Complex.I_sq

theorem poly_sum (N : ℕ) (L : Form n) (z : Row n) :
    poly N L z = ∑ i ∈ range N, ∑ j ∈ range N, coeff i * coeff j * test L i j z := by
  simp only [poly,trunc,sum_mul,mul_sum,test]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit m k in
theorem drift_sum (N : ℕ) (L : Form n) (w : Ω × Γ) :
    (∑ i ∈ range (N+1), ∑ j ∈ range (N+1), coeff i * coeff j * drift B r G L i j s w) =
    symbol L * poly N L (point B r G s w) * ↑(radius B r (speed n) s w.2 ^ 2) := by
  rw [sum_range_succ',show (∑ j ∈ range (N+1), coeff 0 * coeff j * drift B r G L 0 j s w) = 0 by
    simp [drift,source],add_zero,poly_sum,mul_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_range_succ',show drift B r G L (i+1) 0 s w = 0 by simp [drift,source],
    mul_zero,add_zero,mul_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [drift,Nat.add_sub_cancel,value,← mul_assoc,coeff_source]

theorem term_eq (u : ℂ) (i : ℕ) : coeff i * u^i = (Complex.I / 2 * u)^i / (i.factorial:ℂ) := by
  rw [coeff,div_mul_eq_mul_div,mul_pow]

theorem trunc_limit (u : ℂ) :
    Tendsto (fun N => trunc N u) atTop (𝓝 (Complex.exp (Complex.I / 2 * u))) := by
  rw [Complex.exp_eq_exp_ℂ]
  simpa only [trunc,term_eq] using
    (NormedSpace.expSeries_div_hasSum_exp (Complex.I / 2 * u)).tendsto_sum_nat

theorem poly_limit (L : Form n) (z : Row n) :
    Tendsto (fun N => poly N L z) atTop (𝓝 (wave L z)) := by
  rw [wave,argF,mul_add,Complex.exp_add]
  exact (trunc_limit _).mul (trunc_limit _)

theorem trunc_bound (N : ℕ) (u : ℂ) :
    ‖trunc N u‖ ≤ NormedSpace.exp ‖Complex.I / 2 * u‖ := by
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans
    (((NormedSpace.expSeries_div_hasSum_exp ‖Complex.I / 2 * u‖).summable.sum_le_tsum _
      (fun j _ => by positivity)).trans_eq (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq))
  intro i _
  simp only [term_eq,norm_div,norm_pow,Complex.norm_natCast,le_refl]

theorem wave_norm (L : Form n) (z : Row n) : ‖wave L z‖ = 1 := by
  simp [wave,argF,Complex.norm_exp,Complex.mul_re]

theorem poly_bound (R : ℝ) (L : Form n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc 0 R, ∀ z, OnSphere z → ∀ N, ‖poly N L (u • z)‖ ≤ C := by
  let f (p : ℝ × Row n) := ‖Complex.I / 2 * L (p.1 • p.2)‖
  have hc : Continuous f := by unfold f;fun_prop
  obtain ⟨D,hD⟩ := (isCompact_Icc.prod sphere_compact).exists_bound_of_continuousOn
    (s := Icc 0 R ×ˢ {z : Row n | OnSphere z}) hc.continuousOn
  refine ⟨Real.exp D * Real.exp D,by positivity,?_⟩
  intro u hu z hz N
  have hd : f (u,z) ≤ D := (Real.le_norm_self _).trans (hD (u,z) ⟨hu,hz⟩)
  have he (v : ℂ) (hv : ‖v‖ = ‖L (u • z)‖) : ‖trunc N v‖ ≤ Real.exp D := by
    refine (trunc_bound N v).trans ?_
    rw [← Real.exp_eq_exp_ℝ,Real.exp_le_exp,norm_mul,hv,← norm_mul]
    exact hd
  rw [poly,norm_mul]
  exact mul_le_mul (he _ rfl) (he _ (RCLike.norm_conj _)) (norm_nonneg _) (exp_pos _).le

end FlagAreas.Lamperti
