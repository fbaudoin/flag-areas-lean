module

public import FlagAreas.Uniqueness.Compare
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Marginal laws on the ordinary product space of complex matrix entries. -/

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

abbrev Entries (n : ℕ) := Fin n → Fin n → ℂ

def readFrame (U : ℝ → Ω → Frame n) (s : ℝ) (x : Ω) : Entries n :=
  fun i j => U s x i j

omit [IsProbabilityMeasure P] in
theorem read_adapted (p : ContinuousFrame P ℱ U) (hs : 0 ≤ s) :
    Measurable[ℱ s.toNNReal] (readFrame U s) := by
  have he := p.entry s.toNNReal
  rw [Real.coe_toNNReal _ hs] at he
  let _ := ℱ s.toNNReal
  exact Measurable.of_eval fun i => Measurable.of_eval fun j => he i j

omit [IsProbabilityMeasure P] in
theorem read_meas (p : ContinuousFrame P ℱ U) (hs : 0 ≤ s) :
    Measurable (readFrame U s) :=
  (read_adapted p hs).mono (ℱ.le _) le_rfl

theorem char_smooth (L : StrongDual ℝ (Entries n)) :
    ContDiff ℝ 2 (fun M : Mat n =>
      Complex.exp ((L (fun i j => M i j) : ℂ) * Complex.I)) := by
  have he : ContDiff ℝ 2 (fun M : Mat n => fun i j => M i j) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
      (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff
  exact ((Complex.ofRealCLM.contDiff.comp (L.contDiff.comp he)).mul
    contDiff_const).cexp

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem agree_of_map (hu : Measurable (readFrame U s)) (hv : Measurable (readFrame V s))
    (h : (P.restrict A).map (readFrame U s) = (Q.restrict B).map (readFrame V s)) :
    Agree P U A Q V B s := by
  intro F hF
  have hm : Continuous (fun z : Entries n => F (Matrix.of z)) :=
    hF.continuous.comp (continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i))
  have he := congrArg (fun μ => ∫ z : Entries n, F (Matrix.of z) ∂μ) h
  rw [integral_map hu.aemeasurable hm.aestronglyMeasurable,
    integral_map hv.aemeasurable hm.aestronglyMeasurable] at he
  exact he

theorem Agree.map (h : Agree P U A Q V B s)
    (hu : Measurable (readFrame U s)) (hv : Measurable (readFrame V s)) :
    (P.restrict A).map (readFrame U s) = (Q.restrict B).map (readFrame V s) := by
  apply Measure.ext_of_charFunDual
  funext L
  have hc : Continuous (fun z => Complex.exp ((L z : ℂ) * Complex.I)) := by fun_prop
  rw [charFunDual_apply, charFunDual_apply,
    integral_map hu.aemeasurable hc.aestronglyMeasurable,
    integral_map hv.aemeasurable hc.aestronglyMeasurable]
  exact h _ (char_smooth L)

theorem Agree.inter (h : Agree P U A Q V B s)
    (hu : Measurable (readFrame U s)) (hv : Measurable (readFrame V s))
    {E : Set (Entries n)} (he : MeasurableSet E) :
    Agree P U (readFrame U s ⁻¹' E ∩ A) Q V (readFrame V s ⁻¹' E ∩ B) s := by
  apply agree_of_map hu hv
  rw [← Measure.restrict_restrict (hu he), ← Measure.restrict_restrict (hv he),
    ← Measure.restrict_map hu he, ← Measure.restrict_map hv he, h.map hu hv]

end FlagAreas.Uniqueness
