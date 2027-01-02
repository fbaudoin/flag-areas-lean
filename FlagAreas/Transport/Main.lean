module

public import FlagAreas.Transport.Rotation
public import FlagAreas.Projective.Special
public import FlagAreas.Bundle.Integral

/-! Horizontal transport from any prescribed frame over the initial flag. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Transport

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t T : ℝ} {M : Mesh T} [IsProbabilityMeasure P]

open FlagAreas.Normal
variable [NeZero n] {W : Ω → Frame n} {V : ℝ → Ω → Frame n}

structure Lift (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (X : ℝ → Ω → FullFlag n)
    (W : Ω → Frame n) (U : ℝ → Ω → Frame n) : Prop where
  frame : ContinuousFrame P ℱ U
  horizontal : Unitary.HorizontalProblem P ℱ U
  start : U 0 =ᵐ[P] W
  over : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → projection U t x = X t x

theorem select_lift (p : Diffusion P ℱ X) (hw : Measurable[ℱ 0] W)
    (he : ∀ᵐ x ∂P, flag (W x) = X 0 x) :
    ∃ a, Lift P ℱ X W (rotate (gauge ∘ W) (run a X)) := by
  obtain ⟨a,c,b,hi,hx⟩ := canonical p
  have hz := gauge_borel.comp hw
  refine ⟨a,rotated c hz,
    Unitary.horizontal_iff.mpr (rotate_problem c b (.inr rfl) hz),?_,?_⟩
  · filter_upwards [hi,he] with x hx h
    simp only [rotate,Symmetry.twist,Function.comp_apply,hx,← h,restore]
  filter_upwards [hx] with x h t ht
  exact (Symmetry.flag_phase _ _).trans (h t ht)

theorem exists_lift (p : Diffusion P ℱ X) (hw : Measurable[ℱ 0] W)
    (he : ∀ᵐ x ∂P, flag (W x) = X 0 x) :
    ∃ U, Lift P ℱ X W U := by
  obtain ⟨a,h⟩ := select_lift p hw he
  exact ⟨_,h⟩

omit [IsProbabilityMeasure P] [NeZero n] in
theorem Lift.matrix (p : Lift P ℱ X W U) : MatrixProblem horizontalDir P ℱ U :=
  Unitary.horizontal_iff.mp p.horizontal

theorem Lift.unique {𝒢 : Filtration ℝ≥0 m} (p : Lift P ℱ X W U) (q : Lift P 𝒢 X W V) :
    ∀ᵐ x ∂P, ∀ t, 0 ≤ t → U t x = V t x :=
  pathwise p.frame p.matrix q.frame q.matrix (p.start.trans q.start.symm)
    (fun t ht => (p.over.and q.over).mono fun _ h => (h.1 t ht).trans (h.2 t ht).symm)

theorem Lift.converges (p : Lift P ℱ X W U) (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (fun N ω => predict (W ω) (Affine.flags X ω) M N)
      atTop (U T) := by
  refine (limit p.frame p.matrix ht M).congr (fun N => ?_) .rfl
  filter_upwards [p.start,p.over] with ω hi he
  have H : Affine.flags (projection U) ω = Affine.flags X ω :=
    funext fun t => he _ t.val_nonneg
  rw [hi,H]

omit [NeZero n] in
theorem Lift.connection (p : Lift P ℱ X W U) (ht : 0 ≤ T) (M : Mesh T)
    (a : ℝ) (j : Fin n) :
    TendstoInMeasure P (meshSum (Bundle.step a j) U M) atTop (fun _ => 0) :=
  Bundle.horizontal_integral p.frame p.matrix ht M a j

omit [NeZero n] in
theorem Lift.determinant (p : Lift P ℱ X W U) :
    ∀ᵐ x ∂P, ∀ t, 0 ≤ t → (U t x : Mat n).det = (W x : Mat n).det := by
  filter_upwards [p.start,Projective.det_constant p.frame p.matrix] with x hi he t ht
  rw [he t ht,hi]

end FlagAreas.Transport
