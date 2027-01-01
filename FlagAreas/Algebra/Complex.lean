module

public import FlagAreas.Stratonovich.Bracket

/-! Complex linear combinations of real limits in probability. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Algebra

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {B : Noise n Ω}
    {s t : ℝ} {M : Mesh t}
    [IsProbabilityMeasure P]

theorem components {X : ℕ → Ω → ℂ} {Y : Ω → ℂ}
    (hr : TendstoInMeasure P (fun k ω => (X k ω).re) atTop (fun ω => (Y ω).re))
    (hi : TendstoInMeasure P (fun k ω => (X k ω).im) atTop (fun ω => (Y ω).im)) :
    TendstoInMeasure P X atTop Y := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hr hi ⊢
  intro ε he
  have H := (hr _ (half_pos he)).add (hi _ (half_pos he))
  rw [zero_add] at H
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun N => ?_) H
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  change ε ≤ ‖X N ω - Y ω‖ at hω
  by_cases hx : ε/2 ≤ ‖(X N ω).re - (Y ω).re‖
  · exact Or.inl hx
  right
  change ε/2 ≤ ‖(X N ω).im - (Y ω).im‖
  have K := Complex.norm_le_abs_re_add_abs_im (X N ω - Y ω)
  simp only [Complex.sub_re,Complex.sub_im,← Real.norm_eq_abs] at K
  linarith

theorem combination {ι : Type*} (I : Finset ι) (c : ι → ℂ)
    {X : ι → ℕ → Ω → ℝ} {Y : ι → Ω → ℝ}
    (h : ∀ i ∈ I, TendstoInMeasure P (X i) atTop (Y i)) :
    TendstoInMeasure P (fun k ω => ∑ i ∈ I, c i * X i k ω) atTop
      (fun ω => ∑ i ∈ I, c i * Y i ω) := by
  apply components
  · simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      sub_zero] using Driver.sum I (fun i hi => scalar (h i hi) (c i).re)
  simpa only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    zero_add] using Driver.sum I (fun i hi => scalar (h i hi) (c i).im)

end FlagAreas.Algebra
