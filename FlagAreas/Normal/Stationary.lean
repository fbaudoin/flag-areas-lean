module

public import FlagAreas.Normal.Start

/-! Invariance of normalized quotient volume for the flag transition laws. -/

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

open Construction

theorem volume_act (V : Frame n) : (volume n).map (act V) = volume n := by
  rw [volume,Measure.map_map (act_meas V) (flag_measurable n)]
  have he : act V ∘ flag = flag ∘ (V * ·) := funext (act_flag V)
  rw [he,← Measure.map_map (flag_measurable n) (measurable_const_mul V),
    Measure.IsMulLeftInvariant.map_mul_left_eq_self]

theorem action_meas (n : ℕ) :
    Measurable (fun z : FullFlag n × Frame n => act z.2 z.1) := by
  have h := (joint n).measurable.comp
    (show Measurable (Prod.swap : FullFlag n × Frame n → _) from measurable_swap)
  exact h

theorem invariant (ν : Measure (Frame n)) [IsProbabilityMeasure ν] :
    evolve (volume n) ν = volume n := by
  ext E he
  rw [evolve,Measure.map_apply (action_meas n) he,Measure.prod_apply_symm (action_meas n he)]
  have H (V : Frame n) : volume n (act V ⁻¹' E) = volume n E := by
    rw [← Measure.map_apply (act_meas V) he,volume_act]
  change (∫⁻ V, volume n (act V ⁻¹' E) ∂ν) = _
  simp [H]

theorem Diffusion.marginal (p : Diffusion P ℱ X) (q : ContinuousFrame Q 𝒢 V')
    (hq : MatrixProblem direction Q 𝒢 V') (h0 : ∀ᵐ y ∂Q, V' 0 y = 1) (ht : 0 ≤ t) :
    P.map (X t) = evolve (P.map (X 0)) (Q.map (V' t)) := by
  simpa only [Measure.restrict_univ,sub_zero] using p.transition q hq h0 le_rfl
    MeasurableSet.univ ht

theorem Diffusion.stationary [NeZero n] (p : Diffusion P ℱ X)
    (hi : P.map (X 0) = volume n) (ht : 0 ≤ t) :
    P.map (X t) = volume n := by
  obtain ⟨Q,V,q,h0,hq⟩ := matrix_solution (1 : Frame n) direction_skew
  have : IsProbabilityMeasure ((Q : Measure _).map (V t)) :=
    (Measure.isProbabilityMeasure_map_iff (Normal.observed q ht).aemeasurable).mpr inferInstance
  rw [p.marginal q hq h0 ht,hi,invariant]

end FlagAreas.Normal
