module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Basic

open MeasureTheory

public section

namespace FlagAreas

/-- Cost of dropping the terminal weight in Section 4.4. The intended phase
is exp(i ⟪u, θ(t)⟫ / t). Only its modulus matters here. -/
theorem weight_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {phase : Ω → ℂ} {w : Ω → ℝ}
    (unit : ∀ᵐ ω ∂P, ‖phase ω‖ = 1) (le : ∀ᵐ ω ∂P, w ω ≤ 1)
    (hi : Integrable phase P) (hw : Integrable (fun ω => (w ω : ℂ) * phase ω) P)
    (he : Integrable (fun ω => 1 - w ω) P) :
    dist (∫ ω, (w ω : ℂ) * phase ω ∂P) (∫ ω, phase ω ∂P) ≤
      ∫ ω, 1 - w ω ∂P := by
  rw [dist_comm, dist_eq_norm, ← integral_sub hi hw]
  apply norm_integral_le_of_norm_le he
  filter_upwards [unit, le] with ω hu hl
  change ‖phase ω - (w ω : ℂ) * phase ω‖ ≤ 1 - w ω
  rw [← one_sub_mul, norm_mul, hu, mul_one, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hl)]

end FlagAreas
