module

public import FlagAreas.SkewProduct.Representation

/-! Reconstruction in the positive-pivot section of the flag bundle. -/

open FlagAreas.Berger FlagAreas.Construction
open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.SkewProduct

variable {n : ℕ}


open Area

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}

def liftMatrix (Z : Mat n) (a : State n) : Mat n :=
  Matrix.of fun i j => Z i j / (colLength Z j : ℂ) * cexp (↑(a j) * I)

theorem lift_eq (hv : InChart V r) (a : State n)
    (he : ∀ j, (‖V r j‖ : ℂ) * cexp (↑(a j) * I) = V r j) :
    liftMatrix (chart V r) a = V := by
  let X : OpenFrame r := ⟨V,hv⟩
  have E (j : Fin n) : (phases X j : ℂ) = cexp (↑(a j) * I) := by
    change V r j / (‖V r j‖ : ℂ) = _
    rw [div_eq_iff (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hv j))),mul_comm,he]
  have H := recover_chart X
  ext i j
  have h := congrArg (fun Z : OpenFrame r => Z.val i j) H
  change ((chart_image V hv).frame * phaseMatrix (phases X)) i j = V i j at h
  rw [rotate_entry,E] at h
  exact h

theorem recover_wind (p : ContinuousFrame P ℱ U) (hu : ∀ᵐ ω ∂P, U 0 ω = V)
    (hc : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → InChart (U t ω) r)
    (h0 : ∀ j, Complex.arg (V r j) = 0) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t →
      liftMatrix ((projection U t ω).chart r) (wind (rowPath U r) t ω) = U t ω := by
  filter_upwards [p.paths,hu,hc] with ω hw he hn
  intro t ht
  rw [projection,flag_chart]
  apply lift_eq (hn t ht)
  intro j
  have H := increment_phase (z := fun s => U s ω r j)
    ((continuous_subtypeVal.matrix_elem r j).comp_continuousOn hw)
    (fun s hs => hn s hs j) ht
  rw [he,h0,zero_add] at H
  simpa only [wind,WithLp.ofLp_toLp,max_eq_left ht,rowPath] using H

theorem positive_section {W : FullFlag n} (hw : ∀ j, 0 < W.weights r j) :
    ∃ V : Frame n, flag V = W ∧ InChart V r ∧ ∀ j, Complex.arg (V r j) = 0 := by
  obtain ⟨M,rfl⟩ := flag_surjective W
  rw [flag_weights] at hw
  have hm : InChart M r := by
    intro j hj
    have H := hw j
    simp [weights,hj] at H
  let a := chart_image M hm
  refine ⟨a.frame, (flag_chart_eq a.frame_inChart hm).mp a.chart_frame,a.frame_inChart,?_⟩
  intro j
  rw [a.frame_pivot,← Complex.ofReal_one,← Complex.ofReal_div]
  exact Complex.arg_ofReal_of_nonneg (one_div_nonneg.mpr (a.length_pos j).le)

/-- Construct the horizontal Brownian lift in the section with positive pivot entries.
The frame agrees with the displayed formula simultaneously for all nonnegative times. -/
theorem horizontal_lift (hn : 2 ≤ n) (W : FullFlag n) (hw : ∀ j, 0 < W.weights r j) :
    ∃ (P : Law n) (ℱ : Hist n) (X : FlagPath n) (A : Angles n) (Y : ℝ → Sample n → Frame n),
      WithArea P ℱ r W X A ∧ ContinuousFrame P ℱ Y ∧ MatrixProblem horizontalDir P ℱ Y ∧
      X = projection Y ∧ A = wind (rowPath Y r) ∧
      ∀ᵐ ω ∂(P : Measure _), ∀ t, 0 ≤ t → InChart (Y t ω) r ∧
        liftMatrix ((X t ω).chart r) (A t ω) = Y t ω := by
  obtain ⟨V,rfl,hv,h0⟩ := positive_section hw
  have : NeZero n := ⟨by omega⟩
  obtain ⟨P,U,p,hu,hp⟩ := matrix_solution V horizontalDir_skew
  have e := hp.nonexit (fun M => horizontal_data M r) hn hv p.paths hu
  refine ⟨P,_,projection U,wind (rowPath U r),U,
    ⟨horizontal_projection hn hv p hu hp,hu.mono fun _ hx => congrArg flag hx,
      wind_adapted (fun t j => p.entry t r j),(p.lift e).paths.mono fun _ hx => hx.2,?_⟩,
    p,hp,rfl,rfl,?_⟩
  · unfold projection
    rw [flagCoordinates_eq]
    exact fun t ht M b j => horizontal_partition_area b hn hv p hu hp t ht M j
  · filter_upwards [e,recover_wind p hu e h0] with ω he hr
    exact fun t ht => ⟨he t ht,hr t ht⟩

end FlagAreas.SkewProduct
