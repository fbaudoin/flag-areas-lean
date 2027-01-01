module

public import FlagAreas.Berger.Determination
public import FlagAreas.Uniqueness.Cylinder

/-! Uniqueness in law for sphere diffusions, including the horizontal case. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Berger

variable {n : ℕ}


open Uniqueness (slice slice_pi generate)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {Z : ℝ → Ω → Row n} {s t b : ℝ} {A : Set Ω}
variable {Ω' : Type*} [m' : MeasurableSpace Ω'] {Q : Measure Ω'}
    {ℱ' : Filtration ℝ≥0 m'} {W : ℝ → Ω' → Row n} {B : Set Ω'}

structure MomentProblem (b : ℝ) (P : Measure Ω) (ℱ : Filtration ℝ≥0 m)
    (Z : ℝ → Ω → Row n) : Prop where
  observed : ∀ s : ℝ, 0 ≤ s → Measurable[ℱ s.toNNReal] (Z s)
  sphere : ∀ t, 0 ≤ t → ∀ᵐ ω ∂P, OnSphere (Z t ω)
  evolve : ∀ s, 0 ≤ s → ∀ A, MeasurableSet[ℱ s.toNNReal] A → ∀ L,
    Evolution L b s (moment P Z A L)

theorem Diffusion.toMoments [IsProbabilityMeasure P] (h : Diffusion b P ℱ Z) :
    MomentProblem b P ℱ Z :=
  ⟨h.observed,fun t ht => h.paths.mono fun _ hw => hw.2 t ht,
    fun _ hs _ ha => h.evolution hs ha⟩

def tracePath (Z : ℝ → Ω → Row n) (ω : Ω) (t : ℝ≥0) := Z t ω

namespace MomentProblem

theorem meas (p : MomentProblem b P ℱ Z) (hs : 0 ≤ s) :
    Measurable (Z s) := (p.observed s hs).mono (ℱ.le _) le_rfl

theorem trace_meas (p : MomentProblem b P ℱ Z) : Measurable (tracePath Z) :=
  Measurable.of_eval fun t => p.meas t.val_nonneg

theorem support (p : MomentProblem b P ℱ Z) (hs : 0 ≤ s) (A : Set Ω) :
    ∀ᵐ z ∂(P.restrict A).map (Z s), OnSphere z := by
  rw [ae_map_iff (p.meas hs).aemeasurable sphere_compact.isClosed.measurableSet]
  exact ae_restrict_of_ae (p.sphere s hs)

theorem transfer (p : MomentProblem b P ℱ Z) (q : MomentProblem b Q ℱ' W)
    (hs : 0 ≤ s) (hi : (P.restrict A).map (Z s) = (Q.restrict B).map (W s))
    (L : Form n) (i j : ℕ) : moment P Z A L i j s = moment Q W B L i j s := by
  have hm := (test_smooth L i j).continuous.measurable.aestronglyMeasurable
    (μ := (P.restrict A).map (Z s))
  unfold moment
  rw [← integral_map (p.meas hs).aemeasurable hm, hi,
    integral_map (q.meas hs).aemeasurable (test_smooth L i j).continuous.measurable.aestronglyMeasurable]

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem propagate (p : MomentProblem b P ℱ Z) (q : MomentProblem b Q ℱ' W)
    (hs : 0 ≤ s) (ht : s ≤ t)
    (ha : MeasurableSet[ℱ s.toNNReal] A) (hb : MeasurableSet[ℱ' s.toNNReal] B)
    (hi : (P.restrict A).map (Z s) = (Q.restrict B).map (W s)) :
    (P.restrict A).map (Z t) = (Q.restrict B).map (W t) := by
  have hr := hs.trans ht
  apply sphere_ext (p.support hr _) (q.support hr _)
  intro L i j
  rw [integral_map (p.meas hr).aemeasurable (test_smooth L i j).continuous.measurable.aestronglyMeasurable,
    integral_map (q.meas hr).aemeasurable (test_smooth L i j).continuous.measurable.aestronglyMeasurable]
  exact (p.evolve _ hs _ ha L).unique (q.evolve _ hs _ hb L) (p.transfer q hs hi L) i j ht

variable {T : Finset ℝ≥0} {f : ℝ≥0 → Set (ℝ≥0 → Row n)}

omit [IsProbabilityMeasure P] in
theorem seen (p : MomentProblem b P ℱ Z) (hf : ∀ t ∈ T, f t ∈ slice (Row n) t) :
    MeasurableSet[ℱ (T.sup id)] (tracePath Z ⁻¹' ⋂ t ∈ T, f t) := by
  have read (t : ℝ≥0) := p.observed t t.val_nonneg
  simp only [preimage_iInter]
  let _ := ℱ (T.sup id)
  apply Finset.measurableSet_biInter
  intro t ht
  obtain ⟨E,he,eq⟩ := hf t ht
  rw [← eq]
  have hm := read t
  rw [Real.toNNReal_coe] at hm
  exact hm.mono (ℱ.mono (Finset.le_sup (f := id) ht)) le_rfl he

theorem cylinder (p : MomentProblem b P ℱ Z) (q : MomentProblem b Q ℱ' W)
    (init : P.map (Z 0) = Q.map (W 0))
    (hf : ∀ t ∈ T, f t ∈ slice (Row n) t) :
    (P.restrict (tracePath Z ⁻¹' ⋂ t ∈ T, f t)).map (Z ↑(T.sup id)) =
    (Q.restrict (tracePath W ⁻¹' ⋂ t ∈ T, f t)).map (W ↑(T.sup id)) := by
  induction T using Finset.induction_on_max with
  | empty => simpa using init
  | insert t T hlt ih =>
    have hf' : ∀ u ∈ T, f u ∈ slice (Row n) u := fun u hu => hf u (Finset.mem_insert_of_mem hu)
    obtain ⟨E,he,eq⟩ := hf t (Finset.mem_insert_self _ _)
    have hle : T.sup id ≤ t := Finset.sup_le fun u hu => (hlt u hu).le
    have H := p.propagate q (s := ↑(T.sup id : ℝ≥0)) (t := ↑t) (T.sup id).val_nonneg
      (show (T.sup id : ℝ≥0) ≤ (t:ℝ) from hle)
      (by rw [Real.toNNReal_coe]; exact p.seen hf')
      (by rw [Real.toNNReal_coe]; exact q.seen hf') (ih hf')
    rw [Finset.sup_insert, id_eq, sup_eq_left.mpr hle, Finset.set_biInter_insert,
      ← eq, preimage_inter, preimage_inter]
    have K := congrArg (fun μ : Measure (Row n) => μ.restrict E) H
    erw [Measure.restrict_map (p.meas (s := ↑t) t.val_nonneg) he, Measure.restrict_map (q.meas (s := ↑t) t.val_nonneg) he,
      Measure.restrict_restrict (p.meas (s := ↑t) t.val_nonneg he),
      Measure.restrict_restrict (q.meas (s := ↑t) t.val_nonneg he)] at K
    exact K

theorem law (p : MomentProblem b P ℱ Z) (q : MomentProblem b Q ℱ' W)
    (init : P.map (Z 0) = Q.map (W 0)) :
    P.map (tracePath Z) = Q.map (tracePath W) := by
  refine ext_of_generate_finite _ (generate (Row n))
    (isPiSystem_piiUnionInter _ (slice_pi (Row n)) _) ?_ ?_
  · intro E he
    have hm : MeasurableSet E := (generate (Row n)).ge _ (MeasurableSpace.measurableSet_generateFrom he)
    rw [Measure.map_apply p.trace_meas hm, Measure.map_apply q.trace_meas hm]
    obtain ⟨T,_,f,hf,rfl⟩ := he
    have h := congrArg (fun μ : Measure (Row n) => μ univ) (p.cylinder q init hf)
    have hm₁ := p.meas (s := ↑(T.sup id : ℝ≥0)) (T.sup id).val_nonneg
    have hm₂ := q.meas (s := ↑(T.sup id : ℝ≥0)) (T.sup id).val_nonneg
    rw [Measure.map_apply hm₁ MeasurableSet.univ, Measure.map_apply hm₂ MeasurableSet.univ,
      preimage_univ, preimage_univ, Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h
    exact h
  · rw [Measure.map_apply p.trace_meas MeasurableSet.univ,
      Measure.map_apply q.trace_meas MeasurableSet.univ, preimage_univ, preimage_univ,
      measure_univ, measure_univ]

end MomentProblem

theorem Diffusion.law [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (p : Diffusion b P ℱ Z) (q : Diffusion b Q ℱ' W)
    (init : P.map (Z 0) = Q.map (W 0)) :
    P.map (tracePath Z) = Q.map (tracePath W) :=
  p.toMoments.law q.toMoments init

end FlagAreas.Berger
