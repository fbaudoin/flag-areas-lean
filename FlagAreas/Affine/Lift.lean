module

public import FlagAreas.Affine.Section

/-! A measurable lift of any solution of the affine martingale problem. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Construction
open scoped NNReal Matrix.Norms.Operator BigOperators ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Affine

open FlagAreas.Uniqueness

variable {n : ℕ} {r : Fin n} {F : Mat n → ℂ}
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t : ℝ} {A : Set Ω}

open Classical in
def chooseFrame (r : Fin n) (z : AffineSpace n) : Frame n :=
  if h : restore r z ∈ Matrix.unitaryGroup (Fin n) ℂ then ⟨_,h⟩ else 1

theorem chooseFrame_meas (r i j : Fin n) :
    Measurable (fun z => chooseFrame r z i j) := by
  classical
  have hc := (restore_smooth r).continuous
  have hs : IsClosed {z | restore r z ∈ Matrix.unitaryGroup (Fin n) ℂ} := by
    have H := (isCompact_range (continuous_subtypeVal (p := fun M : Mat n =>
      M ∈ Matrix.unitaryGroup (Fin n) ℂ))).isClosed
    rw [Subtype.range_coe] at H
    exact H.preimage hc
  have H (z : AffineSpace n) : chooseFrame r z i j =
      if restore r z ∈ Matrix.unitaryGroup (Fin n) ℂ then restore r z i j else (1 : Mat n) i j := by
    unfold chooseFrame
    split <;> rfl
  simp_rw [H]
  exact Measurable.ite hs.measurableSet
    (((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.continuous.comp hc).measurable)
    measurable_const

def coord (r : Fin n) (W : FullFlag n) : AffineSpace n := fun p => W.chart r p.1 p.2

theorem chooseFrame_spec (W : FullFlag n) (h : ∀ j, 0 < W.weights r j) :
    let V := chooseFrame r (coord r W)
    InChart V r ∧ flag V = W ∧ (V : Mat n) = restore r (coord r W) := by
  obtain ⟨V,rfl⟩ := flag_surjective W
  rw [flag_weights] at h
  have hv : InChart V r := fun j => by
    intro he
    simpa [weights,he] using h j
  have he : coord r (flag V) = ratios r V := by funext p; simp [coord,ratios,chart]
  rw [he]
  have hu : chooseFrame r (ratios r V) = (chart_image V hv).frame := by
    unfold chooseFrame
    rw [restore_ratios V hv,dite_eq_left (chart_image V hv).frame.property]
  rw [hu]
  exact ⟨(chart_image V hv).frame_inChart,restore_flag V hv,(restore_ratios V hv).symm⟩

def lift (r : Fin n) (X : ℝ → Ω → FullFlag n) (t : ℝ) (x : Ω) :=
  chooseFrame r (coordinates X r (max t 0) x)

theorem lift_spec (h : FlagDiffusion P ℱ r X) :
    ∀ᵐ x ∂P, ∀ t, 0 ≤ t → InChart (lift r X t x) r ∧ projection (lift r X) t x = X t x ∧
      (lift r X t x : Mat n) = restore r (coordinates X r t x) := by
  filter_upwards [h.interior] with x hx t ht
  simp only [lift,projection,max_eq_left ht]
  exact chooseFrame_spec _ (hx t ht)

theorem lift_cont (h : FlagDiffusion P ℱ r X) : ContinuousFrame P ℱ (lift r X) := by
  have H (t : ℝ≥0) (i j : Fin n) : Measurable[ℱ t] fun ω => lift r X t ω i j := by
    have hh := (chooseFrame_meas r i j).comp (h.adapted t)
    simpa [lift,Function.comp_def] using! hh
  refine ⟨H,?_,?_⟩
  · intro t ht i j
    simpa [lift,max_eq_right ht.le] using (H 0 i j).mono (ℱ.le _) le_rfl
  filter_upwards [h.paths,lift_spec h] with x hx he
  apply IsInducing.subtypeVal.continuousOn_iff.mpr
  exact ((restore_smooth r).continuous.comp_continuousOn hx).congr (fun t ht => (he t ht).2.2)

end FlagAreas.Affine
