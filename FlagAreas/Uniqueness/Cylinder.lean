module

public import FlagAreas.Uniqueness.Marginal

/-! Propagation through ordered finite observation times. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Construction
open scoped NNReal Matrix.Norms.Operator BigOperators

@[expose] public noncomputable section

namespace FlagAreas.Uniqueness

variable {n : ℕ} {D : Directions n} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
    {U : ℝ → Ω → Frame n} {s t : ℝ} {A : Set Ω} {F : Mat n → ℂ}
variable {Ω' : Type*} [m' : MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {ℱ' : Filtration ℝ≥0 m'}
    {V : ℝ → Ω' → Frame n} {B : Set Ω'}

abbrev Trace (n : ℕ) := ℝ≥0 → Entries n

def tracePath (U : ℝ → Ω → Frame n) (x : Ω) : Trace n :=
  fun t => readFrame U t x

omit [IsProbabilityMeasure P] in
theorem trace_meas (p : ContinuousFrame P ℱ U) : Measurable (tracePath U) :=
  Measurable.of_eval fun t => read_meas p t.val_nonneg

def slice (E : Type*) [MeasurableSpace E] (t : ℝ≥0) : Set (Set (ℝ≥0 → E)) :=
  {A | ∃ B : Set E, MeasurableSet B ∧ (fun z : ℝ≥0 → E => z t) ⁻¹' B = A}

theorem slice_pi (E : Type*) [MeasurableSpace E] (t : ℝ≥0) : IsPiSystem (slice E t) := by
  rintro A ⟨E,hE,rfl⟩ B ⟨G,hG,rfl⟩ _
  exact ⟨E ∩ G,hE.inter hG,rfl⟩

theorem generate (E : Type*) [MeasurableSpace E] :
    (inferInstance : MeasurableSpace (ℝ≥0 → E)) =
      MeasurableSpace.generateFrom (piiUnionInter (slice E) univ) := by
  apply le_antisymm
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply MeasurableSpace.generateFrom_mono
    rintro A ⟨t,B,he,rfl⟩
    exact subset_piiUnionInter (π := slice E) (mem_univ t) ⟨B,he,rfl⟩
  · apply generateFrom_piiUnionInter_le
    intro t
    apply MeasurableSpace.generateFrom_le
    rintro A ⟨E,he,rfl⟩
    exact measurable_pi_apply t he

variable {T : Finset ℝ≥0} {f : ℝ≥0 → Set (Trace n)}

omit [IsProbabilityMeasure P] in
theorem seen (p : ContinuousFrame P ℱ U) (hf : ∀ t ∈ T, f t ∈ slice (Entries n) t) :
    MeasurableSet[ℱ (T.sup id)] (tracePath U ⁻¹' ⋂ t ∈ T, f t) := by
  have hread (t : ℝ≥0) : Measurable[ℱ t] (readFrame U t) := by
    have h := read_adapted p (s := (t:ℝ)) t.val_nonneg
    rw [Real.toNNReal_coe] at h
    exact h
  simp only [preimage_iInter]
  let _ := ℱ (T.sup id)
  apply Finset.measurableSet_biInter
  intro t ht
  obtain ⟨E,he,eq⟩ := hf t ht
  rw [← eq]
  have hm := hread t
  exact hm.mono (ℱ.mono (Finset.le_sup (f := id) ht)) le_rfl he

theorem cylinder [NeZero n] (hD : ∀ i j, Skew (D i j))
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (q : ContinuousFrame Q ℱ' V) (hq : MatrixProblem D Q ℱ' V)
    (init : Agree P U univ Q V univ 0)
    (hf : ∀ t ∈ T, f t ∈ slice (Entries n) t) :
    Agree P U (tracePath U ⁻¹' ⋂ t ∈ T, f t) Q V
      (tracePath V ⁻¹' ⋂ t ∈ T, f t) (T.sup id : ℝ≥0) := by
  induction T using Finset.induction_on_max with
  | empty => simpa using init
  | insert t T hlt ih =>
    have hf' : ∀ u ∈ T, f u ∈ slice (Entries n) u := fun u hu => hf u (Finset.mem_insert_of_mem hu)
    obtain ⟨E,he,eq⟩ := hf t (Finset.mem_insert_self _ _)
    have hle : T.sup id ≤ t := Finset.sup_le fun u hu => (hlt u hu).le
    have H := (ih hf').propagate hD p hp q hq (show 0 ≤ (↑(T.sup id) : ℝ) from (T.sup id).val_nonneg)
      (show (T.sup id : ℝ≥0) ≤ (t:ℝ) from hle)
      (by rw [Real.toNNReal_coe]; exact seen p hf')
      (by rw [Real.toNNReal_coe]; exact seen q hf')
    rw [Finset.sup_insert, id_eq, sup_eq_left.mpr hle, Finset.set_biInter_insert,
      ← eq, preimage_inter, preimage_inter]
    exact H.inter (read_meas p t.val_nonneg) (read_meas q t.val_nonneg) he

/-- Equality on the product σ-algebra over *all* nonnegative times. -/
theorem law [NeZero n] (hD : ∀ i j, Skew (D i j))
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (q : ContinuousFrame Q ℱ' V) (hq : MatrixProblem D Q ℱ' V)
    (init : P.map (readFrame U 0) = Q.map (readFrame V 0)) :
    P.map (tracePath U) = Q.map (tracePath V) := by
  have hi : Agree P U univ Q V univ 0 :=
    agree_of_map (read_meas p le_rfl) (read_meas q le_rfl) (by simpa using init)
  refine ext_of_generate_finite _ (generate (Entries n))
    (isPiSystem_piiUnionInter _ (slice_pi (Entries n)) _) ?_ ?_
  · intro E he
    have hm : MeasurableSet E := (generate (Entries n)).ge _ (MeasurableSpace.measurableSet_generateFrom he)
    rw [Measure.map_apply (trace_meas p) hm, Measure.map_apply (trace_meas q) hm]
    obtain ⟨T,_,f,hf,rfl⟩ := he
    have H := (cylinder hD p hp q hq hi hf).map
      (read_meas p (T.sup id).val_nonneg) (read_meas q (T.sup id).val_nonneg)
    have h := congrArg (fun μ : Measure (Entries n) => μ univ) H
    have hm₁ := read_meas p (s := ↑(T.sup id : ℝ≥0)) (T.sup id).val_nonneg
    have hm₂ := read_meas q (s := ↑(T.sup id : ℝ≥0)) (T.sup id).val_nonneg
    rw [Measure.map_apply hm₁ MeasurableSet.univ, Measure.map_apply hm₂ MeasurableSet.univ,
      preimage_univ, preimage_univ, Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h
    exact h
  · rw [Measure.map_apply (trace_meas p) MeasurableSet.univ,
      Measure.map_apply (trace_meas q) MeasurableSet.univ, preimage_univ, preimage_univ,
      measure_univ, measure_univ]

theorem deterministic_law [NeZero n] (hD : ∀ i j, Skew (D i j))
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (q : ContinuousFrame Q ℱ' V) (hq : MatrixProblem D Q ℱ' V)
    {W : Frame n} (i : ∀ᵐ x ∂P, U 0 x = W) (j : ∀ᵐ y ∂Q, V 0 y = W) :
    P.map (tracePath U) = Q.map (tracePath V) := by
  apply law hD p hp q hq
  let c : Entries n := fun i j => W i j
  have he : readFrame U 0 =ᵐ[P] fun _ => c := i.mono fun x hx => by
    unfold readFrame; rw [hx]
  have hf : readFrame V 0 =ᵐ[Q] fun _ => c := j.mono fun x hx => by
    unfold readFrame; rw [hx]
  rw [Measure.map_congr he, Measure.map_congr hf]
  simp

end FlagAreas.Uniqueness
