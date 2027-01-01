module

public import FlagAreas.Rotate.Transfer

/-! Local two-point remainders with zero first-order and second-order drift. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Rotate

open Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {r : Fin n} {φ : Mat n → ℝ} {K : Coefficients n} {δ : ℝ}



variable {F : Family n} {d : Rates n} {Y : Noise n Ω}

theorem vanishes (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (hi : Inside P U r) (hf : LocalPair r f)
    {w : Frame n → Fin n → Fin n → ℝ}
    (hj : ∀ V : Frame n, InChart V r → ∀ i j,
      Jet (fun s => f (V,flow V (D i j) s)) 0 0 (w V i j))
    (hw : ∀ V : Frame n, InChart V r → (∑ i, ∑ j, w V i j) / 2 = 0)
    (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (meshSum (view f) U M) atTop (fun _ => 0) := by
  apply local_zero p hi ht M (Z := fun k => meshSum (view (trim r f k)) U M)
  · intro k
    have H : Centered D (trim r f k) (fun _ => 0) := by
      refine centered_of_jets (w := fun V i j => mask r (scale_pos k) V * w V i j) ?_ ?_
      · intro V i j
        by_cases hv : mask r (scale_pos k) V = 0
        · simp only [trim,Driver.weighted,hv,zero_mul]
          exact ⟨rfl,.of_forall fun _ => differentiableAt_const _,hasDerivAt_const _ _,
            by simp; exact hasDerivAt_const _ _⟩
        have hV : InChart V r := (pivotProduct_ne r V).mp
          (norm_pos_iff.mp ((half_pos (scale_pos k)).trans (mask_large _ hv)))
        simpa only [trim,Driver.weighted,mul_zero] using
          (hj V hV i j).scale (mask r (scale_pos k) V)
      intro V
      simp only [← Finset.mul_sum,mul_div_assoc]
      by_cases hv : mask r (scale_pos k) V = 0
      · simp [hv]
      have hV : InChart V r := (pivotProduct_ne r V).mp
        (norm_pos_iff.mp ((half_pos (scale_pos k)).trans (mask_large _ hv)))
      rw [hw V hV,mul_zero]
    exact (H.converges p hp (hf.trim_smooth k) (fun V => by simp [trim,Driver.weighted,hf.diag])
      continuous_const ht M).congr_right (.of_forall fun _ => by simp [timeIntegral])
  · exact fun _ => .of_forall fun N _ hx => trim_sum M N hx

end FlagAreas.Rotate
