module

public import FlagAreas.Algebra.Complex

/-! Quadratic covariations of complex entries of the skew-Hermitian Brownian driver. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Algebra

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {B : Noise n Ω}
    {s t : ℝ} {M : Mesh t}
    [IsProbabilityMeasure P]

def process (B : Noise n Ω) (t : ℝ) (x : Ω) : Mat n :=
  combine fun i j => B i j t x

omit m in
theorem skew (B : Noise n Ω) (t : ℝ) (x : Ω) : Skew (process B t x) :=
  combine_skew _

def coeff (i j : Fin n) (p : Axes n) : ℂ := direction p.1 p.2 i j

def deltaEntry (B : Noise n Ω) (M : Mesh t) (N k : ℕ) (x : Ω) (i j : Fin n) :=
  process B (M.time N (k+1)) x i j - process B (M.time N k) x i j

omit m in
theorem delta_eq (B : Noise n Ω) (M : Mesh t) (N k : ℕ) (x : Ω) (i j : Fin n) :
    deltaEntry B M N k x i j =
      ∑ p : Axes n, coeff i j p * (Driver.delta B (M.time N k) (M.time N (k+1)) x p : ℂ) := by
  simp only [deltaEntry,process,combine,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,
    Fintype.sum_prod_type,coeff,Driver.delta,Complex.ofReal_sub,mul_sub,Finset.sum_sub_distrib]
  simp only [mul_comm]

def bracket (B : Noise n Ω) (i j k l : Fin n) (M : Mesh t) (N : ℕ) (x : Ω) :=
  ∑ m ∈ Finset.range (M.size N), deltaEntry B M N m x i j * deltaEntry B M N m x k l

omit m in
theorem expand (B : Noise n Ω) (i j k l : Fin n) (M : Mesh t) (N : ℕ) (x : Ω) :
    bracket B i j k l M N x = ∑ z : Axes n × Axes n, (coeff i j z.1 * coeff k l z.2) *
      (Stratonovich.bracket (B z.1.1 z.1.2) (B z.2.1 z.2.2) M N x : ℂ) := by
  simp only [bracket,Stratonovich.bracket,Complex.ofReal_sum,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro m _
  rw [delta_eq,delta_eq,Finset.sum_mul_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [Driver.delta,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

theorem covariation (h : Developed P ℱ U B) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem direction P ℱ U) (i j k l : Fin n) (ht : 0 ≤ t) (M : Mesh t) :
    TendstoInMeasure P (bracket B i j k l M) atTop
      (fun _ => if i = l ∧ k = j then -2 * (t : ℂ) else 0) := by
  have H := combination (Finset.univ : Finset (Axes n × Axes n))
    (fun z => coeff i j z.1 * coeff k l z.2) (fun z _ =>
      Stratonovich.standard_bracket h p hp z.1.1 z.1.2 z.2.1 z.2.2 ht M)
  apply H.congr
  · intro N
    exact .of_forall fun x => (expand B i j k l M N x).symm
  filter_upwards with x
  rw [Fintype.sum_prod_type]
  have e (x y : Axes n) : (x.1 = y.1 ∧ x.2 = y.2) ↔ x = y := Prod.ext_iff.symm
  simp only [e,apply_ite Complex.ofReal,Complex.ofReal_zero,mul_ite,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,← Finset.sum_mul]
  rw [Fintype.sum_prod_type]
  simp only [coeff,basis_cov,ite_mul,zero_mul]

def conjugateBracket (B : Noise n Ω) (i j k l : Fin n) (M : Mesh t) (N : ℕ) (x : Ω) :=
  ∑ m ∈ Finset.range (M.size N), deltaEntry B M N m x i j * conj (deltaEntry B M N m x k l)

omit m in
theorem conjugate_eq (B : Noise n Ω) (i j k l : Fin n) (M : Mesh t) (N : ℕ) (x : Ω) :
    conjugateBracket B i j k l M N x = -bracket B i j l k M N x := by
  rw [conjugateBracket,bracket,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m _
  have K (s : ℝ) : conj (process B s x k l) = -process B s x l k :=
    neg_eq_iff_eq_neg.mp ((skew B s x).entry k l).symm
  simp only [deltaEntry,map_sub,K]
  ring

theorem conjugate_covariation (h : Developed P ℱ U B) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem direction P ℱ U) (i j k l : Fin n) (ht : 0 ≤ t) (M : Mesh t) :
    TendstoInMeasure P (conjugateBracket B i j k l M) atTop
      (fun _ => if i = k ∧ j = l then 2 * (t : ℂ) else 0) := by
  have H := covariation h p hp i j l k ht M
  rw [tendstoInMeasure_iff_measureReal_norm] at H ⊢
  intro ε he
  specialize H ε he
  by_cases e : i = k ∧ j = l
  · simpa only [e.1,e.2,and_self,ite_true,conjugate_eq,neg_mul,← neg_add',
      norm_neg,sub_neg_eq_add,neg_sub] using H
  have e' : ¬ (i = k ∧ l = j) := by grind
  simpa only [e,e',ite_false,conjugate_eq,sub_zero,norm_neg] using H

theorem entry_brackets (h : Developed P ℱ U B) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem direction P ℱ U) (i j : Fin n) (ht : 0 ≤ t) (M : Mesh t) :
    TendstoInMeasure P (conjugateBracket B i j i j M) atTop (fun _ => 2 * (t : ℂ)) ∧
    TendstoInMeasure P (bracket B i j i j M) atTop
      (fun _ => if i = j then -2 * (t : ℂ) else 0) := by
  exact ⟨by simpa using conjugate_covariation h p hp i j i j ht M,
    by simpa using covariation h p hp i j i j ht M⟩

end FlagAreas.Algebra
