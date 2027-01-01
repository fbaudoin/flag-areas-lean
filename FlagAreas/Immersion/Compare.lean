module

public import FlagAreas.Immersion.Weight

/-! Matching two path laws after conditioning on past events. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Immersion

open FlagAreas.Normal FlagAreas.Construction
open scoped ENNReal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

variable {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} {𝒢 : Filtration ℝ≥0 k}
    {Y : ℝ → Γ → FullFlag n} {V' : ℝ → Γ → Frame n}
    {s t : ℝ} {A : Set Ω} {B : Set Γ} {w : Ω → ℝ≥0∞}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open Uniqueness

variable {T : ℝ≥0} {S : Finset ℝ≥0} {f : ℝ≥0 → Set (ℝ≥0 → FullFlag n)}
    {v : Γ → ℝ≥0∞} [IsFiniteMeasure (Q.withDensity v)]

omit m in
theorem earlier_cylinder (X : ℝ → Ω → FullFlag n)
    (hf : ∀ t ∈ S, f t ∈ slice (FullFlag n) t) (ht : S.sup id ≤ T) :
    Affine.flags X ⁻¹' (⋂ t ∈ S, f t) = segment X (elapsed T) ⁻¹' (⋂ t ∈ S, f t) := by
  ext x
  simp only [mem_preimage,mem_iInter]
  apply forall_congr' fun t => forall_congr' fun h => ?_
  obtain ⟨E,_,he⟩ := hf t h
  have H : t ≤ T := (Finset.le_sup (f := id) h).trans ht
  simp only [← he,mem_preimage,Affine.flags,Normal.segment,Normal.elapsed,min_eq_left (show (t:ℝ) ≤ T from H)]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsFiniteMeasure (Q.withDensity v)] in
theorem past_map (p : Diffusion P ℱ X) (q : Diffusion Q 𝒢 Y)
    {R : Measure Ω} {L : Measure Γ}
    (init : R.map (segment X (elapsed T)) = L.map (segment Y (elapsed T)))
    (hf : ∀ t ∈ S, f t ∈ slice (FullFlag n) t) (ht : S.sup id ≤ T) :
    (R.restrict (Affine.flags X ⁻¹' ⋂ t ∈ S, f t)).map (X T) =
      (L.restrict (Affine.flags Y ⁻¹' ⋂ t ∈ S, f t)).map (Y T) := by
  have hm : MeasurableSet (⋂ t ∈ S, f t) := by
    apply Finset.measurableSet_biInter
    intro t h
    obtain ⟨E,he,eq⟩ := hf t h
    rw [← eq]
    exact measurable_pi_apply t he
  have G := congrArg (fun μ : Measure (ℝ≥0 → FullFlag n) =>
    (μ.restrict (⋂ t ∈ S, f t)).map (fun z => z T)) init
  have hx := segment_meas p (elapsed_nn T)
  have hy := segment_meas q (elapsed_nn T)
  erw [Measure.restrict_map hx hm,Measure.restrict_map hy hm,
    Measure.map_map (measurable_pi_apply T) hx,Measure.map_map (measurable_pi_apply T) hy] at G
  rw [earlier_cylinder X hf ht,earlier_cylinder Y hf ht]
  simpa only [Function.comp_def,Normal.segment,Normal.elapsed,min_self] using G

theorem compare [NeZero n] (p : Diffusion P ℱ X) (q : Diffusion Q 𝒢 Y)
    (ha : MeasurableSet[ℱ T] A) (hv : Measurable[𝒢 T] v)
    (init : (P.restrict A).map (segment X (elapsed T)) =
      (Q.withDensity v).map (segment Y (elapsed T)))
    (hf : ∀ t ∈ S, f t ∈ slice (FullFlag n) t) :
    ((P.restrict A).restrict (Affine.flags X ⁻¹' ⋂ t ∈ S, f t)).map (X ((max T (S.sup id) : ℝ≥0))) =
      ((Q.withDensity v).restrict (Affine.flags Y ⁻¹' ⋂ t ∈ S, f t)).map (Y ((max T (S.sup id) : ℝ≥0))) := by
  induction S using Finset.induction_on_max with
  | empty =>
    rw [max_eq_left (show (∅ : Finset ℝ≥0).sup id ≤ T by simp)]
    exact past_map p q init hf (by simp)
  | insert t S hlt ih =>
    have hle : S.sup id ≤ t := Finset.sup_le fun u hu => (hlt u hu).le
    rcases le_total t T with ht|ht
    · have h : (insert t S).sup id ≤ T := by rw [Finset.sup_insert,id_eq];exact sup_le ht (hle.trans ht)
      rw [max_eq_left h]
      exact past_map p q init hf h
    have hf' : ∀ u ∈ S, f u ∈ slice (FullFlag n) u := fun u hu => hf u (Finset.mem_insert_of_mem hu)
    obtain ⟨E,he,eq⟩ := hf t (Finset.mem_insert_self _ _)
    let u := max T (S.sup id)
    have hu : (u:ℝ) ≤ t := max_le ht hle
    have hx := path_seen p hf'
    have hy := path_seen q hf'
    obtain ⟨R,V,c,hi,hp⟩ := matrix_solution (1 : Frame n) direction_skew
    have Hx := (ℱ.mono (le_max_right T _) _ hx).inter (ℱ.mono (le_max_left _ (S.sup id)) _ ha)
    have Hy := 𝒢.mono (le_max_right T _) _ hy
    have Hw := hv.mono (𝒢.mono (le_max_left T (S.sup id))) le_rfl
    have htu : (0 : ℝ) ≤ u := u.val_nonneg
    have K := p.transition c hp hi (s := (u : ℝ)) htu (A := (Affine.flags X ⁻¹' ⋂ t ∈ S, f t) ∩ A)
      (by erw [Real.toNNReal_coe]; exact Hx) hu
    have L := weighted_event q c hp hi (s := (u : ℝ)) htu hu (w := v)
      (A := Affine.flags Y ⁻¹' ⋂ t ∈ S, f t)
      (by erw [Real.toNNReal_coe]; exact Hw) (by erw [Real.toNNReal_coe]; exact Hy)
    erw [← Measure.restrict_restrict (ℱ.le _ _ hx),ih hf',← L] at K
    rw [Finset.sup_insert,id_eq,sup_eq_left.mpr hle,max_eq_right ht,Finset.set_biInter_insert,
      ← eq,preimage_inter,preimage_inter]
    have G := congrArg (fun μ : Measure (FullFlag n) => μ.restrict E) K
    have hm := p.observed t.val_nonneg
    have hn := q.observed t.val_nonneg
    erw [Measure.restrict_map hm he,Measure.restrict_map hn he,
      Measure.restrict_restrict (hm he),Measure.restrict_restrict (hn he)] at G
    exact G

theorem compare_law [NeZero n] (p : Diffusion P ℱ X) (q : Diffusion Q 𝒢 Y)
    (ha : MeasurableSet[ℱ T] A) (hv : Measurable[𝒢 T] v)
    (init : (P.restrict A).map (segment X (elapsed T)) =
      (Q.withDensity v).map (segment Y (elapsed T))) :
    (P.restrict A).map (Affine.flags X) = (Q.withDensity v).map (Affine.flags Y) := by
  refine ext_of_generate_finite _ (generate (FullFlag n))
    (isPiSystem_piiUnionInter _ (slice_pi (FullFlag n)) _) ?_ ?_
  · intro E he
    have H : MeasurableSet E := (generate (FullFlag n)).ge _
      (MeasurableSpace.measurableSet_generateFrom he)
    rw [Measure.map_apply p.meas H,Measure.map_apply q.meas H]
    obtain ⟨S,_,f,hf,rfl⟩ := he
    have K := congrArg (fun μ : Measure (FullFlag n) => μ univ)
      (compare p q ha hv init hf)
    have ht := (max T (S.sup id)).val_nonneg
    erw [Measure.map_apply (p.observed ht) MeasurableSet.univ,
      Measure.map_apply (q.observed ht) MeasurableSet.univ,preimage_univ,preimage_univ,
      Measure.restrict_apply_univ,Measure.restrict_apply_univ] at K
    exact K
  · have K := congrArg (fun μ : Measure (ℝ≥0 → FullFlag n) => μ univ) init
    simp only [Measure.map_apply (segment_meas p (elapsed_nn T)) MeasurableSet.univ,
      Measure.map_apply (segment_meas q (elapsed_nn T)) MeasurableSet.univ,preimage_univ] at K
    simpa only [Measure.map_apply p.meas MeasurableSet.univ,
      Measure.map_apply q.meas MeasurableSet.univ,preimage_univ] using K

end FlagAreas.Immersion
