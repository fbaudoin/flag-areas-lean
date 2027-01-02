module

public import FlagAreas.JacobiProcess.Problem
public import FlagAreas.Uniqueness.Cylinder

/-! Uniqueness of the Jacobi path law. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.JacobiProcess

open FlagAreas.Koornwinder (rest)
open SimplexJacobi (Shape)
variable {n : ℕ} {u : Shape (n+1)} {x y : Coord (n+1)} {t s : ℝ}

open FlagAreas.Construction
open scoped NNReal
open SimplexJacobi (raw raw_cont)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Point n} {z : Point n}
open Uniqueness
variable {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 k} {Y : ℝ → Γ → Point n} {A : Set Ω} {B : Set Γ}

structure Transitions (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (X : ℝ → Ω → Point n)
    (K : ℝ → Kernel (Point n) (Point n)) : Prop where
  adapted : ∀ a : ℝ≥0, Measurable[ℱ a] (X a)
  markov : ∀ (s : ℝ≥0) (t : ℝ), (s:ℝ) ≤ t → ∀ A, MeasurableSet[ℱ s] A →
    (P.restrict A).map (X t) = (((P.restrict A).map (X s)).compProd (K (t-s))).snd

variable {K : ℝ → Kernel (Point n) (Point n)}

omit [IsProbabilityMeasure P] in
theorem Transitions.meas (p : Transitions P ℱ X K) (ht : 0 ≤ t) : Measurable (X t) :=
  (p.adapted ⟨t,ht⟩).mono (ℱ.le _) le_rfl

def trajectory (X : ℝ → Ω → Point n) (ω : Ω) (r : ℝ≥0) := X r ω

omit [IsProbabilityMeasure P] in
theorem trajectory_meas (p : Transitions P ℱ X K) : Measurable (trajectory X) :=
  Measurable.of_eval fun t => p.meas t.val_nonneg

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem propagate (p : Transitions P ℱ X K) (q : Transitions Q 𝒢 Y K)
    (hs : 0 ≤ s) (ht : s ≤ t) (ha : MeasurableSet[ℱ s.toNNReal] A)
    (hb : MeasurableSet[𝒢 s.toNNReal] B)
    (he : (P.restrict A).map (X s) = (Q.restrict B).map (Y s)) :
    (P.restrict A).map (X t) = (Q.restrict B).map (Y t) := by
  have H := p.markov s.toNNReal t (by simpa [Real.coe_toNNReal _ hs] using ht) A ha
  have K := q.markov s.toNNReal t (by simpa [Real.coe_toNNReal _ hs] using ht) B hb
  rw [Real.coe_toNNReal _ hs,he] at H
  rw [Real.coe_toNNReal _ hs] at K
  exact H.trans K.symm

variable {T : Finset ℝ≥0} {f : ℝ≥0 → Set (ℝ≥0 → Point n)}

omit [IsProbabilityMeasure P] in
theorem path_seen (p : Transitions P ℱ X K) (hf : ∀ t ∈ T, f t ∈ slice (Point n) t) :
    MeasurableSet[ℱ (T.sup id)] (trajectory X ⁻¹' ⋂ t ∈ T, f t) := by
  simp only [preimage_iInter]
  have hread := p.adapted
  let _ := ℱ (T.sup id)
  apply Finset.measurableSet_biInter
  intro t ht
  obtain ⟨E,he,eq⟩ := hf t ht
  rw [← eq]
  exact (hread t).mono (ℱ.mono (Finset.le_sup (f := id) ht)) le_rfl he


omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem cylinder_map (p : Transitions P ℱ X K) (q : Transitions Q 𝒢 Y K)
    (init : P.map (X 0) = Q.map (Y 0))
    (hf : ∀ t ∈ T, f t ∈ slice (Point n) t) :
    (P.restrict (trajectory X ⁻¹' ⋂ t ∈ T, f t)).map (X (T.sup id : ℝ≥0)) =
    (Q.restrict (trajectory Y ⁻¹' ⋂ t ∈ T, f t)).map (Y (T.sup id : ℝ≥0)) := by
  induction T using Finset.induction_on_max with
  | empty => simpa using init
  | insert t T hlt ih =>
    have hf' : ∀ u ∈ T, f u ∈ slice (Point n) u := fun u hu => hf u (Finset.mem_insert_of_mem hu)
    obtain ⟨E,he,eq⟩ := hf t (Finset.mem_insert_self _ _)
    have hle : T.sup id ≤ t := Finset.sup_le fun u hu => (hlt u hu).le
    have H := propagate (s := (T.sup id : ℝ≥0)) (t := t) p q (T.sup id).val_nonneg (show (T.sup id : ℝ≥0) ≤ (t:ℝ) from hle)
      (by rw [Real.toNNReal_coe]; exact path_seen p hf')
      (by rw [Real.toNNReal_coe]; exact path_seen q hf') (ih hf')
    rw [Finset.sup_insert,id_eq,sup_eq_left.mpr hle,Finset.set_biInter_insert,
      ← eq,preimage_inter,preimage_inter]
    have K := congrArg (fun μ : Measure (Point n) => μ.restrict E) H
    erw [Measure.restrict_map (p.meas t.val_nonneg) he,
      Measure.restrict_map (q.meas t.val_nonneg) he,
      Measure.restrict_restrict (p.meas t.val_nonneg he),
      Measure.restrict_restrict (q.meas t.val_nonneg he)] at K
    exact K

/-- The initial distribution determines the law of the whole Jacobi process. -/
theorem Transitions.path_law (p : Transitions P ℱ X K) (q : Transitions Q 𝒢 Y K)
    (init : P.map (X 0) = Q.map (Y 0)) :
    P.map (trajectory X) = Q.map (trajectory Y) := by
  refine ext_of_generate_finite _ (generate (Point n))
    (isPiSystem_piiUnionInter _ (slice_pi (Point n)) _) ?_ ?_
  · intro E he
    have hm : MeasurableSet E := (generate (Point n)).ge _
      (MeasurableSpace.measurableSet_generateFrom he)
    rw [Measure.map_apply (trajectory_meas p) hm,Measure.map_apply (trajectory_meas q) hm]
    obtain ⟨T,_,f,hf,rfl⟩ := he
    have H := congrArg (fun μ : Measure (Point n) => μ univ) (cylinder_map p q init hf)
    erw [Measure.map_apply (p.meas (T.sup id).val_nonneg) MeasurableSet.univ,
      Measure.map_apply (q.meas (T.sup id).val_nonneg) MeasurableSet.univ,
      preimage_univ,preimage_univ,Measure.restrict_apply_univ,Measure.restrict_apply_univ] at H
    exact H
  · rw [Measure.map_apply (trajectory_meas p) MeasurableSet.univ,
      Measure.map_apply (trajectory_meas q) MeasurableSet.univ,preimage_univ,preimage_univ,
      measure_univ,measure_univ]

omit [IsProbabilityMeasure P] in
theorem Motion.transitions (p : Motion P ℱ X u z) : Transitions P ℱ X (kernel u z) :=
  ⟨p.adapted,p.markov⟩

theorem Motion.path_law (p : Motion P ℱ X u z) (q : Motion Q 𝒢 Y u z) :
    P.map (trajectory X) = Q.map (trajectory Y) :=
  p.transitions.path_law q.transitions ((p.law le_rfl).trans (q.law le_rfl).symm)

end FlagAreas.JacobiProcess
