module

public import FlagAreas.Affine.Marginal

/-! Uniqueness in law for the standalone affine flag martingale problem. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Construction
open scoped NNReal Matrix.Norms.Operator BigOperators ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Affine

open FlagAreas.Uniqueness

variable {n : ℕ} {r : Fin n} {F : Mat n → ℂ}
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t : ℝ} {A : Set Ω}
variable {Ω' : Type*} [m' : MeasurableSpace Ω'] {Q : Measure Ω'}
    {ℱ' : Filtration ℝ≥0 m'} {V : ℝ → Ω' → Frame n} {B : Set Ω'}
    {Y : ℝ → Ω' → FullFlag n}

def path (r : Fin n) (X : ℝ → Ω → FullFlag n) (x : Ω) (t : ℝ≥0) := coordinates X r t x

theorem path_meas (p : FlagDiffusion P ℱ r X) : Measurable (path r X) :=
  Measurable.of_eval fun t => coord_meas p t.val_nonneg

variable {T : Finset ℝ≥0} {f : ℝ≥0 → Set (ℝ≥0 → AffineSpace n)}

theorem path_seen (p : FlagDiffusion P ℱ r X) (hf : ∀ t ∈ T, f t ∈ slice (AffineSpace n) t) :
    MeasurableSet[ℱ (T.sup id)] (path r X ⁻¹' ⋂ t ∈ T, f t) := by
  simp only [preimage_iInter]
  have hread := p.adapted
  let _ := ℱ (T.sup id)
  apply Finset.measurableSet_biInter
  intro t ht
  obtain ⟨E,he,eq⟩ := hf t ht
  rw [← eq]
  exact (hread t).mono (ℱ.mono (Finset.le_sup (f := id) ht)) le_rfl he

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem cylinder_map (p : FlagDiffusion P ℱ r X) (q : FlagDiffusion Q ℱ' r Y)
    (init : P.map (coordinates X r 0) = Q.map (coordinates Y r 0))
    (hf : ∀ t ∈ T, f t ∈ slice (AffineSpace n) t) :
    (P.restrict (path r X ⁻¹' ⋂ t ∈ T, f t)).map (coordinates X r (T.sup id : ℝ≥0)) =
    (Q.restrict (path r Y ⁻¹' ⋂ t ∈ T, f t)).map (coordinates Y r (T.sup id : ℝ≥0)) := by
  induction T using Finset.induction_on_max with
  | empty => simpa using init
  | insert t T hlt ih =>
    have hf' : ∀ u ∈ T, f u ∈ slice (AffineSpace n) u := fun u hu => hf u (Finset.mem_insert_of_mem hu)
    obtain ⟨E,he,eq⟩ := hf t (Finset.mem_insert_self _ _)
    have hle : T.sup id ≤ t := Finset.sup_le fun u hu => (hlt u hu).le
    have H := propagate (s := (T.sup id : ℝ≥0)) (t := t) p q (T.sup id).val_nonneg (show (T.sup id : ℝ≥0) ≤ (t:ℝ) from hle)
      (by rw [Real.toNNReal_coe]; exact path_seen p hf')
      (by rw [Real.toNNReal_coe]; exact path_seen q hf') (ih hf')
    rw [Finset.sup_insert,id_eq,sup_eq_left.mpr hle,Finset.set_biInter_insert,
      ← eq,preimage_inter,preimage_inter]
    have K := congrArg (fun μ : Measure (AffineSpace n) => μ.restrict E) H
    erw [Measure.restrict_map (coord_meas p t.val_nonneg) he,
      Measure.restrict_map (coord_meas q t.val_nonneg) he,
      Measure.restrict_restrict (coord_meas p t.val_nonneg he),
      Measure.restrict_restrict (coord_meas q t.val_nonneg he)] at K
    exact K

/-- Only the original affine test identities and initial distribution are needed. -/
theorem law (p : FlagDiffusion P ℱ r X) (q : FlagDiffusion Q ℱ' r Y)
    (init : P.map (coordinates X r 0) = Q.map (coordinates Y r 0)) :
    P.map (path r X) = Q.map (path r Y) := by
  refine ext_of_generate_finite _ (generate (AffineSpace n))
    (isPiSystem_piiUnionInter _ (slice_pi (AffineSpace n)) _) ?_ ?_
  · intro E he
    have hm : MeasurableSet E := (generate (AffineSpace n)).ge _
      (MeasurableSpace.measurableSet_generateFrom he)
    rw [Measure.map_apply (path_meas p) hm,Measure.map_apply (path_meas q) hm]
    obtain ⟨T,_,f,hf,rfl⟩ := he
    have H := congrArg (fun μ : Measure (AffineSpace n) => μ univ) (cylinder_map p q init hf)
    erw [Measure.map_apply (coord_meas p (T.sup id).val_nonneg) MeasurableSet.univ,
      Measure.map_apply (coord_meas q (T.sup id).val_nonneg) MeasurableSet.univ,
      preimage_univ,preimage_univ,Measure.restrict_apply_univ,Measure.restrict_apply_univ] at H
    exact H
  · rw [Measure.map_apply (path_meas p) MeasurableSet.univ,
      Measure.map_apply (path_meas q) MeasurableSet.univ,preimage_univ,preimage_univ,
      measure_univ,measure_univ]

open Symmetry

def rebuild (r : Fin n) (w : ℝ≥0 → AffineSpace n) (t : ℝ≥0) : FullFlag n :=
  flag (chooseFrame r (w t))

theorem rebuild_meas (r : Fin n) : Measurable (rebuild r) := by
  apply Measurable.of_eval
  intro t E hE
  obtain ⟨B,hB,he⟩ := flag_event hE
  have H : (fun w => rebuild r w t) ⁻¹' E =
      (fun w : ℝ≥0 → AffineSpace n => entries (chooseFrame r (w t))) ⁻¹' B :=
    Set.ext fun w => (he _).symm
  rw [H]
  exact (Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (chooseFrame_meas r i j).comp (measurable_pi_apply t)) hB

def flags (X : ℝ → Ω → FullFlag n) (x : Ω) (t : ℝ≥0) := X t x

omit [IsProbabilityMeasure P] in
theorem lift_flags (p : FlagDiffusion P ℱ r X) :
    flagPath (lift r X) =ᵐ[P] flags X := by
  filter_upwards [lift_spec p] with x hx
  exact funext fun t => (hx t t.val_nonneg).2.1

omit [IsProbabilityMeasure P] in
theorem flags_meas (p : FlagDiffusion P ℱ r X) : AEMeasurable (flags X) P :=
  (flagPath_meas (lift_cont p)).aemeasurable.congr (lift_flags p)

omit [IsProbabilityMeasure P] in
theorem flags_map (p : FlagDiffusion P ℱ r X) :
    P.map (flags X) = (P.map (path r X)).map (rebuild r) := by
  rw [Measure.map_map (rebuild_meas r) (path_meas p),← Measure.map_congr (lift_flags p)]
  congr 1
  funext x t
  simp [flagPath,projection,lift,rebuild,path]

/-- Equality of the path laws on nested flags, with the quotient measurable space. -/
theorem flag_law (p : FlagDiffusion P ℱ r X) (q : FlagDiffusion Q ℱ' r Y)
    (init : P.map (coordinates X r 0) = Q.map (coordinates Y r 0)) :
    P.map (flags X) = Q.map (flags Y) := by
  rw [flags_map p,flags_map q,law p q init]


end FlagAreas.Affine
