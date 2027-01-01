module

public import FlagAreas.Normal.Weak

/-! The horizontal trace-metric gradient and its defining property along projected curves. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

def curve (U : Frame n) {H : Mat n} (hh : Skew H) (t : ℝ) :=
  flag (⟨flow U H t,flow_unitary U hh t⟩ : Frame n)

theorem flow_derivative {f : FullFlag n → ℂ} (h : Smooth f) (U : Frame n) (hh : Skew H) :
    HasDerivAt (fun t => f (curve U hh t)) (along H h.extensor U) 0 := by
  have E (t : ℝ) : f (curve U hh t) = h.extensor (flow U H t) :=
    (h.eval ⟨_,flow_unitary U hh t⟩).symm
  simp_rw [E]
  have K := (h.regular.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 (flow_deriv U H 0)
  rw [flow_zero] at K
  exact K

theorem along_horizontal (hf : ContDiff ℝ 2 F) (hi : Affine.invariant F)
    (U : Frame n) (i j : Fin n) :
    along (horizontalDir i j) F U = along (direction i j) F U := by
  by_cases he : i = j
  · subst j
    rw [along_eq hf (direction_skew i i)]
    simp [direction,vertical_constant hi,horizontalDir,along]
  simp [horizontalDir,he]

variable {f g : FullFlag n → ℝ}

def gradient (h : Smooth (fun W => (f W:ℂ))) (U : Frame n) :=
  combine (fun i j => (along (direction i j) h.extensor U).re)

theorem horizontal (h : Smooth (fun W => (f W:ℂ))) (U : Frame n) :
    Skew (gradient h U) ∧ Horizontal (gradient h U) := by
  have hs : Skew (gradient h U) := combine_skew _
  refine ⟨hs,(horizontal_iff hs).mpr fun i => ?_⟩
  rw [show vertical i = direction i i by simp [direction],gradient,metric_combine_direction,
    ← along_horizontal h.regular h.basic]
  simp [horizontalDir,along]

theorem dual (h : Smooth (fun W => (f W:ℂ))) (U : Frame n) (hh : Skew H) :
    metric (gradient h U) H = (along H h.extensor U).re := by
  have he (i j : Fin n) : metric (direction i j) H = metric H (direction i j) := by
    rw [metric,trace_mul_comm,metric]
  have E := congrArg (fun A => (along A h.extensor U).re) (expansion hh)
  simp only [combine,along,Matrix.mul_sum,Matrix.mul_smul,map_sum,map_smul,Complex.re_sum,
    Complex.smul_re,smul_eq_mul] at E
  simpa only [gradient,metric_combine,along,he,mul_comm (Complex.re _) _] using E

theorem gradient_derivative (h : Smooth (fun W => (f W:ℂ))) (U : Frame n) (hh : Skew H) :
    HasDerivAt (fun t => f (curve U hh t)) (metric (gradient h U) H) 0 := by
  rw [dual h U hh]
  exact deriv_re (flow_derivative h U hh)

theorem gradient_unique (h : Smooth (fun W => (f W:ℂ))) (U : Frame n)
    {A : Mat n} (ha : Skew A)
    (he : ∀ H : Mat n, ∀ hh : Skew H,
      HasDerivAt (fun t => f (curve U hh t)) (metric A H) 0) : A = gradient h U :=
  metric_ext ha (horizontal h U).1 fun i j =>
    (he _ (direction_skew i j)).unique (gradient_derivative h U (direction_skew i j))

theorem along_real (h : Smooth (fun W => (f W:ℂ))) (U : Frame n) (hh : Skew H) :
    along H h.extensor U = ↑(metric (gradient h U) H) :=
  (flow_derivative h U hh).unique (gradient_derivative h U hh).ofReal_comp

theorem energy_metric (h : Smooth (fun W => (f W:ℂ))) (k : Smooth (fun W => (g W:ℂ))) (U : Frame n) :
    h.energy k (flag U) = ↑(metric (gradient h U) (gradient k U)) := by
  rw [h.energy_flag k]
  simp only [pairing,along_horizontal h.regular h.basic,along_horizontal k.regular k.basic,
    along_real h U (direction_skew _ _),along_real k U (direction_skew _ _)]
  have E : metric (gradient h U) (gradient k U) = ∑ i, ∑ j, (along (direction i j) h.extensor U).re * metric (direction i j) (gradient k U) := metric_combine _ _
  rw [E]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [dual h U (direction_skew i j)]
  simp [metric,trace_mul_comm (direction i j) (gradient k U)]

end FlagAreas.Normal
