module

public import FlagAreas.Immersion.Test
public import FlagAreas.Mixture.Area
public import FlagAreas.SkewProduct.Lift

/-! The horizontal lift candidate as a measurable function of the observed past. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Immersion

open FlagAreas.Normal FlagAreas.Construction
open scoped ENNReal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

variable {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} {𝒢 : Filtration ℝ≥0 k}
    {Y : ℝ → Γ → FullFlag n} {V' : ℝ → Γ → Frame n}
    {s t : ℝ} {A : Set Ω} {B : Set Γ} {w : Ω → ℝ≥0∞}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open PathArea Symmetry

variable {a : Selection n}

def phase (a : State n) : Frame n := phaseMatrix fun j => Circle.exp (a j)

theorem phase_cont (n : ℕ) : Continuous (phase (n := n)) :=
  phase_continuous.comp (continuous_pi fun j =>
    Circle.exp.continuous.comp (PiLp.continuous_apply 2 _ j))

def frame (r : Fin n) (W : FullFlag n) := Affine.chooseFrame r (Affine.coord r W)

theorem frame_meas (r : Fin n) : Measurable (frame r) := by
  apply (entry_embedding n).measurable_comp_iff.mp
  exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (Affine.chooseFrame_meas r i j).comp (coords_meas r)

theorem frame_spec (hw : W ∈ Normal.interior r) :
    InChart (frame r W) r ∧ flag (frame r W) = W ∧
    (∀ j, Complex.arg (frame r W r j) = 0) ∧
    ∀ a : State n, (↑(frame r W * phase a) : Mat n) = SkewProduct.liftMatrix (W.chart r) a := by
  obtain ⟨V,rfl⟩ := flag_surjective W
  rw [Normal.interior,mem_ofPred_eq,flag_weights] at hw
  have hv : InChart V r := fun j hj => by simpa [weights,hj] using hw j
  have he : frame r (flag V) = (chart_image V hv).frame := by
    unfold frame
    rw [coords_flag]
    unfold Affine.chooseFrame
    rw [Affine.restore_ratios V hv,dite_eq_left (chart_image V hv).frame.property]
  rw [he]
  refine ⟨(chart_image V hv).frame_inChart,Affine.restore_flag V hv,?_,?_⟩
  · intro j
    rw [(chart_image V hv).frame_pivot,← Complex.ofReal_one,← Complex.ofReal_div]
    exact Complex.arg_ofReal_of_nonneg (one_div_nonneg.mpr ((chart_image V hv).length_pos j).le)
  intro a
  rw [flag_chart]
  ext i j
  rw [phase,rotate_entry,Circle.coe_exp]
  rfl

def lift (a : Selection n) (r : Fin n) (t : ℝ) (z : Paths n) :=
  frame r (z t.toNNReal) * phase (area a r t z)

theorem lift_past (a : Selection n) (r : Fin n) : Past (lift a r) := by
  constructor
  · intro t
    have h : Measurable (fun z : Paths n => frame r (z (t:ℝ).toNNReal)) :=
      (frame_meas r).comp (measurable_pi_apply _)
    exact h.mul ((phase_cont n).measurable.comp (area_meas a r t))
  intro t v w he
  rw [lift,lift,Real.toNNReal_coe,he t le_rfl]
  exact congrArg (fun z => frame r (w t) * phase z) (area_depends a r (T := (t:ℝ)) t.val_nonneg he)

theorem lift_matrix (a : Selection n) (z : Paths n)
    (hz : z t.toNNReal ∈ Normal.interior r) :
    (↑(lift a r t z) : Mat n) = SkewProduct.liftMatrix ((z t.toNNReal).chart r) (area a r t z) :=
  (frame_spec hz).2.2.2 _

end FlagAreas.Immersion
