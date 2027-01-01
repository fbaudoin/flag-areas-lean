module

public import FlagAreas.Symmetry.Twist

/-! The averaged evolution is the same for full and horizontal frames. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Construction
open scoped NNReal Matrix.Norms.Operator BigOperators

@[expose] public noncomputable section

namespace FlagAreas.Symmetry

variable {n : ℕ} {D : Directions n} {F : Mat n → ℂ}
open FlagAreas.Uniqueness

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n}
    {s t : ℝ} {A : Set Ω}
variable [IsProbabilityMeasure P]

def velocity (P : Measure Ω) (U : ℝ → Ω → Frame n) (A : Set Ω)
    (s : ℝ) (D : Directions n) (F : Mat n → ℂ) (L : ℂ →L[ℝ] ℝ)
    (W : Frame n) (t : ℝ) (z : Torus n) :=
  ∫ x in A, L (matrixOperator D (translate F W) (twist U z (t+s) x)) ∂P

theorem velocity_cont (p : ContinuousFrame P ℱ U) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hF : ContDiff ℝ 2 F) (L : ℂ →L[ℝ] ℝ) (W : Frame n) :
    Continuous (velocity P U A s D F L W t) := by
  have H := translate_smooth hF W
  unfold velocity
  simp_rw [matrixOperator_eq D H]
  exact twist_cont p (add_nonneg ht hs) (extendedOperator_continuous D H) L

theorem shifted_cont_torus (p : ContinuousFrame P ℱ U) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hF : ContDiff ℝ 2 F) (L : ℂ →L[ℝ] ℝ) (W : Frame n) :
    Continuous (fun z => shifted P (twist U z) A s F L t W) :=
  twist_cont p (add_nonneg ht hs) (translate_smooth hF W).continuous L

theorem smear_deriv (hd : D = direction ∨ D = horizontalDir)
    (p : ContinuousFrame P ℱ U) (problem : MatrixProblem D P ℱ U)
    (hs : 0 ≤ s) (hA : MeasurableSet[ℱ s.toNNReal] A) (ht : 0 < t)
    (hF : ContDiff ℝ 2 F) (L : ℂ →L[ℝ] ℝ) (W : Frame n) :
    HasDerivAt (fun r => smear P U A s F L r W)
      (∫ z, velocity P U A s D F L W t z ∂haar n) t := by
  have H := translate_smooth hF W
  obtain ⟨C,hC⟩ := twist_bound P A (extendedOperator_continuous D H) L
  have hc := shifted_cont_torus (A := A) p hs ht.le hF L W
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := haar n) (F := fun u z => shifted P (twist U z) A s F L u W)
    (F' := velocity P U A s D F L W) (bound := fun _ => C) (Ioi_mem_nhds ht)
    ((eventually_gt_nhds ht).mono fun u hu =>
      (shifted_cont_torus p hs hu.le hF L W).aestronglyMeasurable)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (velocity_cont p hs ht.le hF L W).aestronglyMeasurable
    (ae_of_all _ fun z u _ => ?_) (integrable_const _) (ae_of_all _ fun z u hu =>
      shifted_deriv (twist_frame p z) (twist_problem hd problem z) hs hA hu hF L W)).2
  unfold velocity
  simp_rw [matrixOperator_eq D H]
  exact hC (twist U z (u+s))

theorem smear_evolution [NeZero n] (hd : D = direction ∨ D = horizontalDir)
    (p : ContinuousFrame P ℱ U) (problem : MatrixProblem D P ℱ U)
    (hs : 0 ≤ s) (hA : MeasurableSet[ℱ s.toNNReal] A)
    (hF : ContDiff ℝ 2 F) (L : ℂ →L[ℝ] ℝ) :
    Evolution (leftJump direction_skew) (smear P U A s F L) := by
  have hD : ∀ i j, Skew (D i j) := by
    rcases hd with rfl | rfl
    · exact direction_skew
    · exact horizontalDir_skew
  refine ⟨smear_cont p hs hF L, fun t ht W =>
    ⟨_,smear_deriv hd p problem hs hA ht hF L W, fun ε hε => ?_⟩⟩
  have hi (V : Frame n) : Integrable
      (fun z => shifted P (twist U z) A s F L t V) (haar n) :=
    (shifted_cont_torus p hs ht.le hF L V).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hv : Integrable (velocity P U A s D F L W t) (haar n) :=
    (velocity_cont p hs ht.le hF L W).integrable_of_hasCompactSupport (.of_compactSpace _)
  filter_upwards [jump_consistent hD (translate_smooth hF W) L ε hε] with k hk
  have he (i : Choice n) : smear P U A s F L t (leftJump direction_skew k W i) =
      smear P U A s F L t (leftJump hD k W i) := by
    rcases hd with rfl | rfl
    · rfl
    · exact smear_invariant _ _ _ _ _ _ _ _ _ _
  simp_rw [he]
  have H := averaged (A := univ) (k := k) (fun i => hi (leftJump hD k W i)) (hi W) hv hε
    (fun z => shifted_error hD (twist_frame p z) hs ht hF L W hε hk)
  simp only [Measure.restrict_univ] at H
  exact H

end FlagAreas.Symmetry
