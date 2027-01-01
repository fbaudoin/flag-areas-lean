module

public import FlagAreas.Gaussian.Model
public import FlagAreas.Berger.Evolution

/-! Uniqueness for triangular moment systems starting at any time. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching FlagAreas.Geometry FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t : ℝ} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n} {Z : ℝ → Ω → ℂ}
    {D : Directions n} {B : Cov n} {r : Fin n} {V : Frame n} {U : ℝ → Ω → Frame n}
    {u : Coord n} {b : ℝ} {k : Index n}
    {W : ℝ → Ω → ℂ} {E : Set Ω}

theorem compare_after {M N : Index n → ℝ → ℂ}
    (mc : ∀ k, ContinuousOn (M k) (Ici s)) (nc : ∀ k, ContinuousOn (N k) (Ici s))
    (md : ∀ r, s < r → ∀ k, HasDerivAt (M k) (rhs u b M k r) r)
    (nd : ∀ r, s < r → ∀ k, HasDerivAt (N k) (rhs u b N k r) r)
    (init : ∀ k, M k s = N k s) (ht : s ≤ t) (k : Index n) : M k t = N k t := by
  induction k using (measure degree).wf.induction generalizing t with
  | h k ih =>
    let c := b + loss u (degree k)
    let F (r : ℝ) := (M k r - N k r) * ↑(Real.exp (c*r))
    have hc : ContinuousOn F (Ici s) := ((mc k).sub (nc k)).mul (by fun_prop)
    have hd (r : ℝ) (hr : s < r) : HasDerivAt F 0 r := by
      have ha : (∑ i, M (lower k i) r * ↑(gain u k i)) =
          ∑ i, N (lower k i) r * ↑(gain u k i) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : k i = 0
        · simp [Endpoint.gain,hi]
        · exact congrArg (· * (↑(gain u k i) : ℂ)) (ih _ (lower_degree hi) hr.le)
      convert ((md r hr k).sub (nd r hr k)).mul
        (((hasDerivAt_id' r).const_mul c).exp.ofReal_comp) using 1
      unfold rhs
      rw [ha]
      simp only [c,Pi.sub_apply]
      push_cast
      ring
    have H := Berger.zero_deriv hc hd ht
    simpa [F,init k,Real.exp_ne_zero,sub_eq_zero] using H

end FlagAreas.Gaussian
