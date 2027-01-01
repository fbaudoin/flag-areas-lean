module

public import FlagAreas.Normal.Forward

/-! Running the independent unitary motion backwards in the averaged test. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

variable {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} {𝒢 : Filtration ℝ≥0 k}
    {V' : ℝ → Γ → Frame n} {s t u : ℝ} {A : Set Ω} {g : FullFlag n → ℂ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem backward (p : Diffusion P ℱ X) (q : ContinuousFrame Q 𝒢 V')
    (hq : MatrixProblem direction Q 𝒢 V') (h : Smooth g)
    (hs : 0 ≤ s) (hA : MeasurableSet[ℱ s.toNNReal] A) (ht : s ≤ t) :
    average P Q A X V' g t 0 = average P Q A X V' g s (t-s) := by
  let F (v a : ℝ) := average P Q A X V' g a (max (t-v) 0)
  let D (v a : ℝ) := average P Q A X V' (generator h) a (max (t-v) 0)
  have hc : ContinuousOn (fun v => F v v) (Icc s t) :=
    (average_cont p q (smooth_cont h) A).comp
      (f := fun v => (v,max (t-v) 0)) (by fun_prop)
      (fun _ hv => ⟨hs.trans hv.1,le_max_right _ _⟩)
  have hd (v : ℝ) (hv : v ∈ Ioo s t) : HasDerivAt (fun a => F a a) 0 v := by
    have d : HasDerivAt (fun a => F a v) (-D v v) v := by
      have K := (second p q hq h (ℱ.le _ _ hA) (hs.trans hv.1.le)
        (sub_pos.mpr hv.2)).scomp v ((hasDerivAt_id' v).const_sub t)
      simp only [neg_smul,one_smul] at K
      unfold D
      rw [max_eq_left (sub_nonneg.mpr hv.2.le)]
      apply K.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hv.2] with a ha
      simp only [F,Function.comp_apply,max_eq_left (sub_nonneg.mpr (le_of_lt ha))]
    have c : ContinuousAt (Function.uncurry D) (v,v) := by
      apply ContinuousAt.comp (f := fun z : ℝ × ℝ => (z.2,max (t-z.1) 0))
        (g := Function.uncurry (average P Q A X V' (generator h)))
      · apply (average_cont p q (gen_cont h) A).continuousAt
        exact prod_mem_nhds (Ici_mem_nhds (hs.trans_lt hv.1))
          (Ici_mem_nhds ((sub_pos.mpr hv.2).trans_le (le_max_left _ _)))
      · fun_prop
    simpa only [neg_add_cancel] using SkewProduct.diagonal_deriv (F := F) (G := D) hv.1
      (fun _ _ _ hu => first p q h hs hA hu (le_max_right _ _)) c d
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc hd
    (intervalIntegrable_const)
  simpa only [intervalIntegral.integral_zero, eq_comm (a := (0 : ℂ)), sub_eq_zero,
    F, sub_self, max_self, max_eq_left (sub_nonneg.mpr ht)] using E

end FlagAreas.Normal
