module

public import FlagAreas.Transport.Split

/-! Quadratic variation of the columns of a horizontal frame. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Transport

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t T : ℝ} {M : Mesh T} [IsProbabilityMeasure P]

open FlagAreas.Normal
variable {B : Driver.Noise n Ω}

def energy (j : Fin n) (p : Mat n × Mat n) := 1 - (overlap p.1 p.2 j).re

theorem overlap_norm (V W : Frame n) (j : Fin n) : ‖overlap V W j‖ ≤ 1 := by
  let Z := V⁻¹ * W
  have H : ‖Z j j‖^2 ≤ 1 := by
    rw [← column_norm Z j]
    exact Finset.single_le_sum (f := fun i => ‖Z i j‖^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  have he : Z j j = overlap V W j := rfl
  rw [he] at H
  nlinarith

theorem energy_eq (V W : Frame n) (j : Fin n) :
    2 * energy j (V,W) = ∑ i, ‖W i j - V i j‖^2 := by
  have h (i : Fin n) : ‖W i j - V i j‖^2 =
      ‖W i j‖^2 + ‖V i j‖^2 - 2 * (conj (V i j) * W i j).re := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
      Complex.sub_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  simp only [energy,overlap,Complex.re_sum,h,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,column_norm]
  ring

theorem energy_jet (V : Frame n) (H : Mat n) (hh : Horizontal H) (j : Fin n) :
    Jet (fun s => energy j (V,flow V H s)) 0 0 (-((H^2) j j).re) := by
  have k := overlap_jet V H j hh
  refine ⟨by simp [energy],?_,?_,?_⟩
  · exact k.regular.mono fun t ht => ((deriv_re ht.hasDerivAt).const_sub 1).differentiableAt
  · simpa using! (deriv_re k.velocity).const_sub 1
  apply (deriv_re k.acceleration).neg.congr_of_eventuallyEq
  exact k.regular.mono fun t ht => ((deriv_re ht.hasDerivAt).const_sub 1).deriv

theorem energy_limit (p : ContinuousFrame P ℱ U) (h : MatrixProblem horizontalDir P ℱ U)
    (ht : 0 ≤ T) (M : Mesh T) (j : Fin n) :
    TendstoInMeasure P (meshSum (view (energy j)) U M) atTop
      (fun _ => T * (n-1 : ℝ)) := by
  have H : Driver.Centered horizontalDir (energy j) (fun _ => (n-1 : ℝ)) := by
    refine Driver.centered_of_jets (fun V i k =>
      energy_jet V _ (horizontalDir_horizontal i k) j) (fun V => ?_)
    have e := congrArg (fun A : Mat n => (A j j).re) (sum_horizontal_sq n)
    simp [Matrix.sum_apply,Complex.re_sum] at e
    simp only [Finset.sum_neg_distrib]
    rw [e]
    ring
  have he : Driver.timeIntegral (fun _ => (n-1 : ℝ)) U T =
      fun _ => T * (n-1 : ℝ) := by funext; simp [Driver.timeIntegral,mul_sub]
  rw [← he]
  exact H.converges p h (contDiff_const.sub (Complex.reCLM.contDiff.comp (overlap_smooth j)))
    (fun V => by simp [energy]) continuous_const ht M

end FlagAreas.Transport
