module

public import FlagAreas.Algebra.Bracket
public import FlagAreas.Stratonovich.Matrix

/-! From real linear probes to convergence in matrix operator norm. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Algebra

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {B : Noise n Ω}
    {s t : ℝ} {M : Mesh t}
    [IsProbabilityMeasure P]

theorem norm_bound (A : Mat n) : ‖A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  rw [Matrix.linfty_opNorm_def]
  have H : ((Finset.univ : Finset (Fin n)).sup fun i => ∑ j, ‖A i j‖₊) ≤
      ∑ i, ∑ j, ‖A i j‖₊ :=
    Finset.sup_le fun i _ => Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖₊)
      (fun _ _ => bot_le) (Finset.mem_univ i)
  simpa using NNReal.coe_le_coe.mpr H

theorem matrix_limit {X : ℕ → Ω → Mat n} {Y : Ω → Mat n}
    (h : ∀ L : Mat n →L[ℝ] ℝ, TendstoInMeasure P (fun k ω => L (X k ω)) atTop
      (fun ω => L (Y ω))) : TendstoInMeasure P X atTop Y := by
  have K (i j : Fin n) : TendstoInMeasure P (fun k ω => ‖(X k ω - Y ω) i j‖) atTop
      (fun _ => 0) := by
    let L := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
    have H : TendstoInMeasure P (fun k ω => X k ω i j) atTop (fun ω => Y ω i j) :=
      components (h (Complex.reCLM.comp L)) (h (Complex.imCLM.comp L))
    rw [tendstoInMeasure_iff_measureReal_norm] at H ⊢
    simpa only [Matrix.sub_apply,sub_zero,norm_norm]
  have H := Driver.sum Finset.univ (fun i _ => Driver.sum Finset.univ fun j _ => K i j)
  rw [tendstoInMeasure_iff_measureReal_norm] at H ⊢
  intro ε he
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => measureReal_mono ?_) (H ε he)
  intro x hx
  simp only [mem_ofPred_eq,Finset.sum_const_zero,sub_zero]
  exact le_trans hx ((norm_bound _).trans (le_abs_self _))

def weighted (a : ℝ) (U : ℝ → Ω → Frame n) (B : Noise n Ω)
    (M : Mesh t) (N : ℕ) (x : Ω) : Mat n :=
  ∑ k ∈ Finset.range (M.size N),
    ((1-a) • (U (M.time N k) x : Mat n) + a • (U (M.time N (k+1)) x : Mat n)) *
      (process B (M.time N (k+1)) x - process B (M.time N k) x)

omit m in
theorem expansion (L : Mat n →L[ℝ] ℝ) (a : ℝ) (U : ℝ → Ω → Frame n) (B : Noise n Ω)
    (M : Mesh t) (N : ℕ) (x : Ω) :
    L (weighted a U B M N x) =
    ∑ i, ∑ j, ∑ k ∈ Finset.range (M.size N),
      ((1-a) * field L i j (U (M.time N k) x) + a * field L i j (U (M.time N (k+1)) x)) *
        (B i j (M.time N (k+1)) x - B i j (M.time N k) x) := by
  simp only [weighted,process,combine,← Finset.sum_sub_distrib,← sub_smul,
    Matrix.mul_sum,Matrix.mul_smul,add_mul,Matrix.smul_mul,map_sum,map_smul,map_add,
    smul_eq_mul,Driver.field,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem ito_limit {c : Rates n} {a : ℝ} (h : Solution P ℱ U B c a)
    (ht : 0 ≤ t) (M : Mesh t) :
    TendstoInMeasure P (weighted 0 U B M) atTop
      (fun x => (U t x : Mat n) - (U 0 x : Mat n) +
        a • ∫ v in (0:ℝ)..t, (U v x : Mat n)) := by
  apply matrix_limit
  intro L
  apply (h.equation L t ht M).congr
  · intro N
    filter_upwards with x
    rw [expansion]
    simp only [itoSum,Driver.ito,sub_zero,one_mul,zero_mul,add_zero]
  filter_upwards [h.continuous.paths] with x hx
  have H : ContinuousOn (fun v => (U v x : Mat n)) (Set.uIcc (0:ℝ) t) := by
    rw [Set.uIcc_of_le ht]
    exact continuous_subtypeVal.comp_continuousOn (hx.mono Icc_subset_Ici_self)
  rw [map_add,map_sub,map_smul,timeIntegral,intervalIntegral.integral_const_mul,
    smul_eq_mul,neg_mul,sub_neg_eq_add]
  exact congrArg (fun z => L (U t x) - L (U 0 x) + a * z)
    (L.intervalIntegral_comp_comm (H.intervalIntegrable (μ := volume)))

theorem symmetric_limit (h : Stratonovich.Equation P U B)
    (ht : 0 ≤ t) (M : Mesh t) :
    TendstoInMeasure P (weighted (1/2) U B M) atTop
      (fun x => (U t x : Mat n) - (U 0 x : Mat n)) := by
  apply matrix_limit
  intro L
  apply (h L t ht M).congr
  · intro N
    filter_upwards with x
    rw [expansion,Stratonovich.symmetric]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  exact .of_forall fun x => (map_sub L _ _).symm

end FlagAreas.Algebra
