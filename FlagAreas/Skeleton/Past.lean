module

public import FlagAreas.Skeleton.Limit

/-! Pass the mode identity to every past event in the history filtration. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Construction
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Skeleton

variable {S : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
variable {P : Measure (Raw ℝ S)} [IsProbabilityMeasure P] {K : ℝ → Kernel S S}
  [∀ t, IsMarkovKernel (K t)] {s t a b : ℝ} {H : Raw ℝ S → ℝ} {f : S → ℝ} {r : ℝ}


variable {z : S}

omit [∀ t, IsMarkovKernel (K t)] [BorelSpace S] in
theorem Law.initial (h : Law K z P) : ∀ᵐ p ∂P, Raw.eval 0 p = z := by
  let F (p : Raw ℝ S) := dist (Raw.eval 0 p) z
  have hc : Continuous F := (Raw.continuous_eval 0).dist continuous_const
  have e : ∫ p, F p ∂P = 0 := (h.start (fun a => dist a z) (by fun_prop)).trans (dist_self _)
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => dist_nonneg)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp e
  filter_upwards [he] with p hp
  exact dist_eq_zero.mp hp

omit [∀ t, IsMarkovKernel (K t)] [BorelSpace S] in
theorem Law.on_event (h : Law K z P) (hf : Mode K f r) {s : ℝ≥0} (ht : (s:ℝ) ≤ t)
    {A : Set (Raw ℝ S)} (ha : MeasurableSet[history P s] A) :
    ∫ p in A, f (Raw.eval t p) ∂P =
      ∫ p in A, Real.exp (-r*(t-s)) * f (Raw.eval (s:ℝ) p) ∂P := by
  have hi (v c : ℝ) : Integrable (fun p => c * f (Raw.eval v p)) P :=
    (continuous_const.mul (hf.cont.comp (Raw.continuous_eval v))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have E := zero_history ((hi t (Real.exp (r*t))).sub (hi s (Real.exp (r*s)))) (A := A) (r := s)
  have e := E (fun G hG => by
    have hg (v : ℝ) : Integrable (fun p => G p * (Real.exp (r*v) * f (Raw.eval v p))) P :=
      (hG.continuous.mul (continuous_const.mul (hf.cont.comp (Raw.continuous_eval v)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [Pi.sub_apply,mul_sub]
    rw [integral_sub (hg t) (hg s),sub_eq_zero]
    exact h.property _ _ s.2 ht f r hf G hG) ha
  simp only [Pi.sub_apply] at e
  rw [integral_sub (hi _ _).integrableOn (hi _ _).integrableOn,sub_eq_zero,
    integral_const_mul,integral_const_mul] at e
  rw [integral_const_mul]
  apply mul_left_cancel₀ (Real.exp_pos (r*t)).ne'
  rw [e,← mul_assoc,← Real.exp_add,show r*t + -r*(t-s) = r*s by ring]

end FlagAreas.Skeleton
