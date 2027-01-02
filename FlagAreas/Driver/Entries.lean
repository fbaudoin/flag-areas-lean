module

public import FlagAreas.Driver.Ratios
public import FlagAreas.Algebra.Complex

/-! Section 3.2, first lemma in complex matrix entries. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {B : Noise n Ω}
    {r k j : Fin n} {T : ℝ}

/-- Entry (s,j) of the skew-Hermitian Brownian driver in the orthonormal basis. -/
def matrixEntry (B : Noise n Ω) (t : ℝ) (x : Ω) (s j : Fin n) : ℂ :=
  ∑ i, ∑ l, B i l t x • direction i l s j

/-- Left sums for the affine coordinate in row k, column j, with pivot r. -/
def entrySum (r k j : Fin n) (U : ℝ → Ω → Frame n) (B : Noise n Ω)
    (M : Mesh T) (N : ℕ) (x : Ω) : ℂ :=
  ∑ a ∈ Finset.range (M.size N),
    let t := M.time N a
    let V := U t x
    ∑ s, (V k s - chart V r k j * V r s) / V r j *
      (matrixEntry B (M.time N (a+1)) x s j - matrixEntry B t x s j)

omit m in
theorem entry_step (V : Frame n) (x : Ω) (s t : ℝ) (L : ℂ →L[ℝ] ℝ) :
    L (∑ a, projected V r k j a * (matrixEntry B t x a j - matrixEntry B s x a j)) =
      ∑ i, ∑ l, ratioField r k j L i l V * (B i l t x - B i l s x) := by
  simp only [matrixEntry,← Finset.sum_sub_distrib,← sub_smul,Finset.mul_sum,map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ratio_field]
  change _ = L (∑ a, projected V r k j a * direction i l a j) * _
  simp only [mul_smul_comm,map_smul,smul_eq_mul,map_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

omit m in
theorem entry_probe (M : Mesh T) (N : ℕ) (x : Ω) (L : ℂ →L[ℝ] ℝ) :
    L (entrySum r k j U B M N x) = itoSum (ratioField r k j L) U B M N x := by
  unfold entrySum
  rw [map_sum]
  change (∑ a ∈ Finset.range (M.size N), L (∑ s, projected (U (M.time N a) x) r k j s *
    (matrixEntry B (M.time N (a+1)) x s j - matrixEntry B (M.time N a) x s j))) = _
  simp_rw [entry_step]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  rfl

variable [IsProbabilityMeasure P]

theorem AffineEquation.entries (h : AffineEquation P r U B) (k j : Fin n)
    (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (entrySum r k j U B M) atTop
      (fun x => chart (U T x) r k j - chart (U 0 x) r k j) := by
  have H (L : ℂ →L[ℝ] ℝ) : TendstoInMeasure P
      (fun N x => L (entrySum r k j U B M N x)) atTop
      (fun x => L (chart (U T x) r k j - chart (U 0 x) r k j)) := by
    simp only [entry_probe,map_sub]
    exact h k j L T ht M
  exact Algebra.components (H Complex.reCLM) (H Complex.imCLM)

/-- A single Brownian family drives every affine coordinate. -/
theorem affine_entries {V : Frame n} (hn : 2 ≤ n) (hv : InChart V r)
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem direction P ℱ U)
    (hi : ∀ᵐ x ∂P, U 0 x = V) :
    ∃ B, Solution P ℱ U B 1 n ∧ Inside P U r ∧
      ∀ (k j : Fin n) (T : ℝ), 0 ≤ T → ∀ M : Mesh T,
        TendstoInMeasure P (entrySum r k j U B M) atTop
          (fun x => chart (U T x) r k j - chart (U 0 x) r k j) := by
  obtain ⟨B,h⟩ := full p hp
  obtain ⟨a,b⟩ := h.affine r hn hv hi (.inl hp)
  exact ⟨B,h,a,fun k j _ ht M => b.entries k j ht M⟩

end FlagAreas.Driver
