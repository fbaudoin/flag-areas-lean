module

public import FlagAreas.Projection
public import FlagAreas.Symmetry.FlagLaw

/-! A smooth ambient extension of the positive-pivot section. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Construction
open scoped NNReal Matrix.Norms.Operator BigOperators ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Affine

open FlagAreas.Uniqueness

variable {n : ℕ} {r : Fin n} {F : Mat n → ℂ}
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t : ℝ} {A : Set Ω}

def assemble (n : ℕ) : AffineSpace n →ₗ[ℝ] Mat n where
  toFun z := Matrix.of fun i j => z (i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def length (r : Fin n) (z : AffineSpace n) (j : Fin n) :=
  Real.sqrt (1 + ∑ i ∈ Finset.univ.erase r, ‖z (i,j)‖ ^ 2)

def restore (r : Fin n) (z : AffineSpace n) :=
  assemble n (fun p => z p / (length r z p.2 : ℂ))

theorem length_pos (r : Fin n) (z : AffineSpace n) (j : Fin n) : 0 < length r z j := by
  unfold length
  positivity

theorem restore_smooth (r : Fin n) : ContDiff ℝ 2 (restore r) := by
  have h (j : Fin n) : ContDiff ℝ 2 (fun z => length r z j) := by
    refine ContDiff.sqrt ?_ (fun _ => by positivity)
    apply contDiff_const.add
    apply ContDiff.sum
    intro i _
    exact (contDiff_apply ℝ (fun _ : IndexPair n => ℂ) (i,j)).norm_sq ℝ
  apply (assemble n).toContinuousLinearMap.contDiff.comp
  apply contDiff_pi.mpr
  intro p
  simp only [div_eq_mul_inv]
  exact (contDiff_apply ℝ (fun _ : IndexPair n => ℂ) p).mul ((Complex.ofRealCLM.contDiff.comp (h p.2)).inv
    (fun z => Complex.ofReal_ne_zero.mpr (length_pos r z p.2).ne'))

theorem restore_ratios (V : Frame n) (hv : InChart V r) :
    restore r (ratios r V) = (chart_image V hv).frame := by
  ext i j
  change chart V r i j / (length r (ratios r V) j : ℂ) =
    chart V r i j / (colLength (chart V r) j : ℂ)
  rw [(chart_image V hv).length_formula]
  rfl

theorem restore_flag (V : Frame n) (hv : InChart V r) : flag (chart_image V hv).frame = flag V :=
  (flag_chart_eq (chart_image V hv).frame_inChart hv).mp (chart_image V hv).chart_frame

def invariant (F : Mat n → ℂ) :=
  ∀ V W : Frame n, flag V = flag W → F V = F W

theorem invariant.restore_eq (h : invariant F) (V : Frame n) (hv : InChart V r) :
    F (restore r (ratios r V)) = F V := by
  rw [restore_ratios V hv]
  exact h _ _ (restore_flag V hv)

end FlagAreas.Affine
