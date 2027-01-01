module

public import FlagAreas.Normal.Transition

/-! Path law uniqueness with arbitrary initial distribution. -/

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

open FlagAreas.Construction FlagAreas.Uniqueness

variable {Y : ℝ → Γ → FullFlag n} {B : Set Γ}

theorem propagate [NeZero n] (p : Diffusion P ℱ X) (q : Diffusion Q 𝒢 Y)
    (hs : 0 ≤ s) (ht : s ≤ t) (ha : MeasurableSet[ℱ s.toNNReal] A)
    (hb : MeasurableSet[𝒢 s.toNNReal] B)
    (he : (P.restrict A).map (X s) = (Q.restrict B).map (Y s)) :
    (P.restrict A).map (X t) = (Q.restrict B).map (Y t) := by
  obtain ⟨R,V,c,hi,hp⟩ := matrix_solution (1 : Frame n) direction_skew
  rw [p.transition c hp hi hs ha ht,q.transition c hp hi hs hb ht,he]

variable {T : Finset ℝ≥0} {f : ℝ≥0 → Set (ℝ≥0 → FullFlag n)}

omit [IsProbabilityMeasure P] in
theorem path_seen (p : Diffusion P ℱ X) (hf : ∀ t ∈ T, f t ∈ slice (FullFlag n) t) :
    MeasurableSet[ℱ (T.sup id)] (Affine.flags X ⁻¹' ⋂ t ∈ T, f t) := by
  simp only [preimage_iInter]
  have hread := p.adapted
  let _ := ℱ (T.sup id)
  apply Finset.measurableSet_biInter
  intro t ht
  obtain ⟨E,he,eq⟩ := hf t ht
  rw [← eq]
  exact (hread t).mono (ℱ.mono (Finset.le_sup (f := id) ht)) le_rfl he

variable [NeZero n]

theorem cylinder_map (p : Diffusion P ℱ X) (q : Diffusion Q 𝒢 Y)
    (init : P.map (X 0) = Q.map (Y 0))
    (hf : ∀ t ∈ T, f t ∈ slice (FullFlag n) t) :
    (P.restrict (Affine.flags X ⁻¹' ⋂ t ∈ T, f t)).map (X (T.sup id : ℝ≥0)) =
    (Q.restrict (Affine.flags Y ⁻¹' ⋂ t ∈ T, f t)).map (Y (T.sup id : ℝ≥0)) := by
  induction T using Finset.induction_on_max with
  | empty => simpa using init
  | insert t T hlt ih =>
    have hf' : ∀ u ∈ T, f u ∈ slice (FullFlag n) u := fun u hu => hf u (Finset.mem_insert_of_mem hu)
    obtain ⟨E,he,eq⟩ := hf t (Finset.mem_insert_self _ _)
    have hle : T.sup id ≤ t := Finset.sup_le fun u hu => (hlt u hu).le
    have H := propagate (s := (T.sup id : ℝ≥0)) (t := t) p q (T.sup id).val_nonneg (show (T.sup id : ℝ≥0) ≤ (t:ℝ) from hle)
      (by rw [Real.toNNReal_coe]; exact path_seen p hf')
      (by rw [Real.toNNReal_coe]; exact path_seen q hf') (ih hf')
    rw [Finset.sup_insert,id_eq,sup_eq_left.mpr hle,Finset.set_biInter_insert,
      ← eq,preimage_inter,preimage_inter]
    have K := congrArg (fun μ : Measure (FullFlag n) => μ.restrict E) H
    erw [Measure.restrict_map (p.observed t.val_nonneg) he,
      Measure.restrict_map (q.observed t.val_nonneg) he,
      Measure.restrict_restrict (p.observed t.val_nonneg he),
      Measure.restrict_restrict (q.observed t.val_nonneg he)] at K
    exact K

/-- The initial distribution determines the law of the whole flag process. -/
theorem Diffusion.law (p : Diffusion P ℱ X) (q : Diffusion Q 𝒢 Y)
    (init : P.map (X 0) = Q.map (Y 0)) :
    P.map (Affine.flags X) = Q.map (Affine.flags Y) := by
  refine ext_of_generate_finite _ (generate (FullFlag n))
    (isPiSystem_piiUnionInter _ (slice_pi (FullFlag n)) _) ?_ ?_
  · intro E he
    have hm : MeasurableSet E := (generate (FullFlag n)).ge _
      (MeasurableSpace.measurableSet_generateFrom he)
    rw [Measure.map_apply (p.meas) hm,Measure.map_apply (q.meas) hm]
    obtain ⟨T,_,f,hf,rfl⟩ := he
    have H := congrArg (fun μ : Measure (FullFlag n) => μ univ) (cylinder_map p q init hf)
    erw [Measure.map_apply (p.observed (T.sup id).val_nonneg) MeasurableSet.univ,
      Measure.map_apply (q.observed (T.sup id).val_nonneg) MeasurableSet.univ,
      preimage_univ,preimage_univ,Measure.restrict_apply_univ,Measure.restrict_apply_univ] at H
    exact H
  · rw [Measure.map_apply (p.meas) MeasurableSet.univ,
      Measure.map_apply (q.meas) MeasurableSet.univ,preimage_univ,preimage_univ,
      measure_univ,measure_univ]

end FlagAreas.Normal
