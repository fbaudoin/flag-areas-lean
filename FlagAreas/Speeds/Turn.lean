module

public import FlagAreas.Speeds.Directions

/-! Turning one column by an independent circular Brownian motion of any speed. -/

open FlagAreas.Berger FlagAreas.Construction FlagAreas.SkewProduct FlagAreas.Uniqueness
open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Speeds

variable {n : ℕ} {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 m} {𝒢 : Filtration ℝ≥0 k} {A : Set (Ω × Γ)}
    {s t : ℝ} {U : ℝ → Ω → Frame n} {V : ℝ → Γ → Frame 1}
    {i : Fin n} {F : Mat n → ℂ} {c : Coord n} {a : ℝ}

theorem speed_deriv (p : ContinuousFrame P ℱ U) (q : ContinuousFrame Q 𝒢 V)
    (hp : MatrixProblem (speedDir c) P ℱ U)
    (hq : MatrixProblem (speedDir (fun _ => a)) Q 𝒢 V)
    (hi : c i = 0) (hf : ContDiff ℝ 2 F)
    (hs : 0 ≤ s) (ha : MeasurableSet[together ℱ 𝒢 s.toNNReal] A) (ht : s < t) :
    HasDerivAt (fun r => ∫ z in A, F (turned i U V r z) ∂P.prod Q)
      (∫ z in A, matrixOperator (speedDir (Function.update c i a)) F
        (turned i U V t z) ∂P.prod Q) t := by
  let f (X : Frame n) := F X
  let g := matrixOperator (speedDir c) F
  let h (X : Frame n) := (a:ℂ)^2 / 2 * verticalPart i F X
  have cf : Continuous f := hf.continuous.comp continuous_subtypeVal
  have cg : Continuous g := matrixOperator_continuous _ hf
  have ch : Continuous h := continuous_const.mul (vertical_cont hf _)
  have ha' : MeasurableSet A := (together ℱ 𝒢).le _ _ ha
  have ht' := hs.trans_lt ht
  simp_rw [speed_step c i a hi]
  unfold turned
  rw [integral_add (pair_int p q cg ht'.le ht'.le).restrict (pair_int p q ch ht'.le ht'.le).restrict]
  apply diagonal_deriv (F := fun r u => ∫ z in A, f (paired i U V r u z) ∂P.prod Q)
    (G := fun r u => ∫ z in A, h (paired i U V r u z) ∂P.prod Q) ht
  · intro r hr u hu
    have hr' := hs.trans hr.le
    apply other_deriv (f := fun a z => f (paired i U V r a z))
      (g := fun a z => h (paired i U V r a z)) ha' hu
      (fun a ha => pair_int p q cf hr' (hs.trans ha.le))
      (fun a ha => pair_int p q ch hr' (hs.trans ha.le))
    · obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn ch.continuousOn
      exact ⟨C,fun _ _ _ => hC _ (mem_univ _)⟩
    intro x b hsb
    have he : MeasurableSet[𝒢 s.toNNReal] {y | (x,y) ∈ A} := by
      let _ := ℱ s.toNNReal
      let _ := 𝒢 s.toNNReal
      exact (measurable_const.prodMk measurable_id) ha
    have hG := hf.comp (insert_smooth i (U r x))
    have D := event_deriv (hq _ hG) (q.bounded _ hG) hs he hsb
    simp only [Function.comp_apply,turn_speed,← turn_coe] at D
    exact D
  · exact (pair_mean_cont p q ch A).continuousAt
      (prod_mem_nhds (Ici_mem_nhds ht') (Ici_mem_nhds ht'))
  · apply section_deriv (f := fun a z => f (paired i U V a t z))
      (g := fun a z => g (paired i U V a t z)) ha' ht
      (fun a ha => pair_int p q cf (hs.trans ha.le) ht'.le)
      (fun a ha => pair_int p q cg (hs.trans ha.le) ht'.le)
    · obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn cg.continuousOn
      exact ⟨C,fun _ _ _ => hC _ (mem_univ _)⟩
    intro y b hsb
    have he : MeasurableSet[ℱ s.toNNReal] {x | (x,y) ∈ A} := by
      let _ := ℱ s.toNNReal
      let _ := 𝒢 s.toNNReal
      exact (measurable_id.prodMk measurable_const) ha
    have hG := translate_smooth hf (phaseMatrix (phasesAt i (V t y)))
    have D := event_deriv (hp _ hG) (p.bounded _ hG) hs he hsb
    simp_rw [speed_translate hf] at D
    exact D

theorem speed_turned (p : ContinuousFrame P ℱ U) (q : ContinuousFrame Q 𝒢 V)
    (hu : ∀ x, ContinuousOn (fun r => U r x) (Ici 0))
    (hv : ∀ y, ContinuousOn (fun r => V r y) (Ici 0))
    (hp : MatrixProblem (speedDir c) P ℱ U)
    (hq : MatrixProblem (speedDir (fun _ => a)) Q 𝒢 V) (hi : c i = 0) :
    MatrixProblem (speedDir (Function.update c i a)) (P.prod Q) (together ℱ 𝒢)
      (turned i U V) := by
  intro f hf
  apply Fair.localTest
  refine fair (frame_regular (turned_cont p q)) (turned_paths i hu hv)
    (hf.continuous.comp continuous_subtypeVal) (matrixOperator_continuous _ hf) ?_
  intro s A ha t ht
  exact speed_deriv p q hp hq hi hf (s := ↑s) s.val_nonneg
    (by rw [Real.toNNReal_coe]; exact ha) ht

end FlagAreas.Speeds
