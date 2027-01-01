module

public import FlagAreas.SkewProduct.Pair

/-! Adding one vertical generator to the forward equation. -/

open FlagAreas.Berger FlagAreas.Construction
open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.SkewProduct

variable {n : ℕ}


variable {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 m} {𝒢 : Filtration ℝ≥0 k} {A : Set (Ω × Γ)}
    {s t : ℝ} {U : ℝ → Ω → Frame n} {V : ℝ → Γ → Frame 1}
    {S : Finset (Fin n)} {i : Fin n} {F : Mat n → ℂ}

open Uniqueness

theorem turn_deriv (p : ContinuousFrame P ℱ U) (q : ContinuousFrame Q 𝒢 V)
    (hp : MatrixProblem (partialDir S) P ℱ U) (hq : MatrixProblem direction Q 𝒢 V)
    (hi : i ∉ S) (hf : ContDiff ℝ 2 F)
    (hs : 0 ≤ s) (ha : MeasurableSet[together ℱ 𝒢 s.toNNReal] A) (ht : s < t) :
    HasDerivAt (fun r => ∫ z in A, F (turned i U V r z) ∂P.prod Q)
      (∫ z in A, matrixOperator (partialDir (Insert.insert i S)) F (turned i U V t z) ∂P.prod Q) t := by
  let f (X : Frame n) := F X
  let g := matrixOperator (partialDir S) F
  let h := verticalPart i F
  have cf : Continuous f := hf.continuous.comp continuous_subtypeVal
  have cg : Continuous g := matrixOperator_continuous _ hf
  have ch : Continuous h := vertical_cont hf _
  have ha' : MeasurableSet A := (together ℱ 𝒢).le _ _ ha
  have ht' := hs.trans_lt ht
  simp_rw [partial_step S i hi]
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
    intro x a hsa
    have he : MeasurableSet[𝒢 s.toNNReal] {y | (x,y) ∈ A} := by
      let _ := ℱ s.toNNReal
      let _ := 𝒢 s.toNNReal
      exact (measurable_const.prodMk measurable_id) ha
    have hG := hf.comp (insert_smooth i (U r x))
    have D := event_deriv (hq _ hG) (q.bounded _ hG) hs he hsa
    simp only [Function.comp_apply,turn_op,← turn_coe] at D
    exact D
  · exact (pair_mean_cont p q ch A).continuousAt
      (prod_mem_nhds (Ici_mem_nhds ht') (Ici_mem_nhds ht'))
  · apply section_deriv (f := fun a z => f (paired i U V a t z))
      (g := fun a z => g (paired i U V a t z)) ha' ht
      (fun a ha => pair_int p q cf (hs.trans ha.le) ht'.le)
      (fun a ha => pair_int p q cg (hs.trans ha.le) ht'.le)
    · obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn cg.continuousOn
      exact ⟨C,fun _ _ _ => hC _ (mem_univ _)⟩
    intro y a hsa
    have he : MeasurableSet[ℱ s.toNNReal] {x | (x,y) ∈ A} := by
      let _ := ℱ s.toNNReal
      let _ := 𝒢 s.toNNReal
      exact (measurable_id.prodMk measurable_const) ha
    have hG := translate_smooth hf (phaseMatrix (phasesAt i (V t y)))
    have D := event_deriv (hp _ hG) (p.bounded _ hG) hs he hsa
    simp_rw [partial_translate hf] at D
    exact D

end FlagAreas.SkewProduct
