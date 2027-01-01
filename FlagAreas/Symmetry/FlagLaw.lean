module

public import FlagAreas.Symmetry.FlagMeasure

/-! Equality of projected flag path laws across the two matrix generators. -/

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
variable {Ω' : Type*} [m' : MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {ℱ' : Filtration ℝ≥0 m'} {V : ℝ → Ω' → Frame n}
    {B : Set Ω'} {D' : Directions n}

def flagPath (U : ℝ → Ω → Frame n) (x : Ω) (t : ℝ≥0) := projection U t x

omit [IsProbabilityMeasure P] in
theorem flagPath_meas (p : ContinuousFrame P ℱ U) : Measurable (flagPath U) :=
  Measurable.of_eval fun t => flag_meas p t.val_nonneg

theorem OrbitAgree.mass (h : OrbitAgree P U A Q V B s)
    (p : ContinuousFrame P ℱ U) (q : ContinuousFrame Q ℱ' V) (hs : 0 ≤ s) :
    P A = Q B := by
  unfold OrbitAgree at h
  have H := h.map (random_meas p hs) (random_meas q hs)
  have he := congrArg (fun μ : Measure (Entries n) => μ univ) H
  rw [Measure.map_apply (random_meas p hs) MeasurableSet.univ,
    Measure.map_apply (random_meas q hs) MeasurableSet.univ,
    preimage_univ, preimage_univ, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
    Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul, one_mul] at he
  exact he

variable {T : Finset ℝ≥0} {f : ℝ≥0 → Set (ℝ≥0 → FullFlag n)}

omit [IsProbabilityMeasure P] in
theorem flag_seen (p : ContinuousFrame P ℱ U) (hf : ∀ t ∈ T, f t ∈ slice (FullFlag n) t) :
    MeasurableSet[ℱ (T.sup id)] (flagPath U ⁻¹' ⋂ t ∈ T, f t) := by
  have hread (t : ℝ≥0) : Measurable[ℱ t] (projection U t) := by
    have h := flag_adapted p (s := (t:ℝ)) t.val_nonneg
    rw [Real.toNNReal_coe] at h
    exact h
  simp only [preimage_iInter]
  let _ := ℱ (T.sup id)
  apply Finset.measurableSet_biInter
  intro t ht
  obtain ⟨E,he,eq⟩ := hf t ht
  rw [← eq]
  exact (hread t).mono (ℱ.mono (Finset.le_sup (f := id) ht)) le_rfl he

theorem projected_law [NeZero n]
    (hd : D = direction ∨ D = horizontalDir) (hd' : D' = direction ∨ D' = horizontalDir)
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (q : ContinuousFrame Q ℱ' V) (hq : MatrixProblem D' Q ℱ' V)
    (init : P.map (projection U 0) = Q.map (projection V 0)) :
    P.map (flagPath U) = Q.map (flagPath V) := by
  refine ext_of_generate_finite _ (generate (FullFlag n))
    (isPiSystem_piiUnionInter _ (slice_pi (FullFlag n)) _) ?_ ?_
  · intro E he
    have hm : MeasurableSet E := (generate (FullFlag n)).ge _
      (MeasurableSpace.measurableSet_generateFrom he)
    rw [Measure.map_apply (flagPath_meas p) hm, Measure.map_apply (flagPath_meas q) hm]
    obtain ⟨T,hall,f,hf,rfl⟩ := he
    clear hall hm
    apply OrbitAgree.mass (s := ↑(T.sup id : ℝ≥0)) _ p q (T.sup id).val_nonneg
    induction T using Finset.induction_on_max with
    | empty => simpa using orbit_initial p q init
    | insert t T hlt ih =>
      have hf' : ∀ u ∈ T, f u ∈ slice (FullFlag n) u :=
        fun u hu => hf u (Finset.mem_insert_of_mem hu)
      obtain ⟨E,he,eq⟩ := hf t (Finset.mem_insert_self _ _)
      have hle : T.sup id ≤ t := Finset.sup_le fun u hu => (hlt u hu).le
      have H := (ih hf').propagate hd hd' p hp q hq (T.sup id).val_nonneg
        (show (T.sup id : ℝ≥0) ≤ (t:ℝ) from hle)
        (by rw [Real.toNNReal_coe]; exact flag_seen p hf')
        (by rw [Real.toNNReal_coe]; exact flag_seen q hf')
      rw [Finset.sup_insert, id_eq, sup_eq_left.mpr hle, Finset.set_biInter_insert,
        ← eq, preimage_inter, preimage_inter]
      exact H.inter p q t.val_nonneg he
  · rw [Measure.map_apply (flagPath_meas p) MeasurableSet.univ,
      Measure.map_apply (flagPath_meas q) MeasurableSet.univ, preimage_univ, preimage_univ,
      measure_univ, measure_univ]

end FlagAreas.Symmetry
