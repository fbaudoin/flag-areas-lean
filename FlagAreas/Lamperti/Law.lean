module

public import FlagAreas.Lamperti.Brownian

/-! Uniqueness in law for the Euclidean process. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry FlagAreas.Clock
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Lamperti

open FlagAreas.Euclidean
open scoped ComplexConjugate

variable {n : ℕ} {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {B : ℝ≥0 → Γ → ℝ}
    {r t s a : ℝ} {z : Row n} {G : Ω → Pinned.Path n}

open Uniqueness (slice slice_pi generate)

namespace Brownian

variable {Z : ℝ → Ω → Row n} {W : ℝ → Γ → Row n} {A : Set Ω} {D : Set Γ}

theorem hist_meas (p : Brownian P Z z) (s : ℝ) : Measurable (history Z s) :=
  Measurable.of_eval fun v => p.obs v v.2.1

theorem trace_meas (p : Brownian P Z z) : Measurable (tracePath Z) :=
  Measurable.of_eval fun v => p.obs v v.val_nonneg

theorem meas (p : Brownian P Z z) (hs : 0 ≤ s) : Measurable (Z s) := p.obs s hs

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem start (p : Brownian P Z z) : P.map (Z 0) = Measure.dirac z := by
  have he : Z 0 =ᵐ[P] fun _ => z := p.paths.mono fun _ hw => hw.1
  rw [Measure.map_congr he]
  simp

omit [IsProbabilityMeasure P] in
theorem next (p : Brownian P Z z) (hs : 0 ≤ s) (ht : s ≤ t)
    (ha : MeasurableSet[known Z s] A) (K : StrongDual ℝ (Row n)) :
    charFunDual ((P.restrict A).map (Z t)) K =
      charFunDual (normal n (t-s).toNNReal) K * charFunDual ((P.restrict A).map (Z s)) K := by
  let f (x : Row n) := Complex.exp (↑(K x) * Complex.I)
  have hf : Measurable f := by unfold f;fun_prop
  obtain ⟨E,hE,rfl⟩ := ha
  let i : Icc 0 s := ⟨s,hs,le_rfl⟩
  let g := E.indicator (fun x : Icc 0 s → Row n => f (x i))
  have hg : Measurable g := (hf.comp (measurable_pi_apply i)).indicator hE
  have hA := p.hist_meas s hE
  have hi := p.law hs ht
  have H := (p.indep hs ht).integral_fun_comp_mul_comp hi.aemeasurable
    (p.hist_meas s).aemeasurable hf.aestronglyMeasurable hg.aestronglyMeasurable
  have he (w : Ω) : f (Z t w - Z s w) * g (history Z s w) =
      (history Z s ⁻¹' E).indicator (fun w => f (Z t w)) w := by
    by_cases hw : history Z s w ∈ E
    · rw [indicator_of_mem (show w ∈ history Z s ⁻¹' E from hw)]
      unfold g
      rw [indicator_of_mem hw]
      change f _ * f (Z s w) = _
      unfold f
      rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add,← map_add,sub_add_cancel]
    simp [g,hw]
  have he' (w : Ω) : g (history Z s w) = (history Z s ⁻¹' E).indicator (fun w => f (Z s w)) w := by
    by_cases hw : history Z s w ∈ E <;> simp [g,hw,i,history] at *
  simp_rw [he,he',integral_indicator hA] at H
  erw [hi.integral_comp hf.aestronglyMeasurable] at H
  rw [charFunDual_apply,charFunDual_apply,charFunDual_apply,
    integral_map (p.meas (hs.trans ht)).aemeasurable hf.aestronglyMeasurable,
    integral_map (p.meas hs).aemeasurable hf.aestronglyMeasurable]
  exact H

theorem propagate (p : Brownian P Z z) (q : Brownian Q W z)
    (hs : 0 ≤ s) (ht : s ≤ t)
    (ha : MeasurableSet[known Z s] A) (hb : MeasurableSet[known W s] D)
    (hi : (P.restrict A).map (Z s) = (Q.restrict D).map (W s)) :
    (P.restrict A).map (Z t) = (Q.restrict D).map (W t) := by
  apply Measure.ext_of_charFunDual
  funext K
  rw [p.next hs ht ha,q.next hs ht hb,hi]

variable {T : Finset ℝ≥0} {f : ℝ≥0 → Set (ℝ≥0 → Row n)}

omit m in
theorem seen (Z : ℝ → Ω → Row n) (hf : ∀ t ∈ T, f t ∈ slice (Row n) t) :
    MeasurableSet[known Z (↑(T.sup id : ℝ≥0) : ℝ)] (tracePath Z ⁻¹' ⋂ t ∈ T, f t) := by
  simp only [preimage_iInter]
  let _ := known Z (↑(T.sup id : ℝ≥0) : ℝ)
  apply Finset.measurableSet_biInter
  intro t ht
  obtain ⟨E,he,eq⟩ := hf t ht
  rw [← eq]
  let i : Icc (0:ℝ) (↑(T.sup id : ℝ≥0) : ℝ) := ⟨t,t.val_nonneg,Finset.le_sup (f := id) ht⟩
  exact ⟨_,measurable_pi_apply i he,rfl⟩

theorem cylinder (p : Brownian P Z z) (q : Brownian Q W z)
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
      (seen Z hf')
      (seen W hf') (ih hf')
    rw [Finset.sup_insert, id_eq, sup_eq_left.mpr hle, Finset.set_biInter_insert,
      ← eq, preimage_inter, preimage_inter]
    have K := congrArg (fun μ : Measure (Row n) => μ.restrict E) H
    erw [Measure.restrict_map (p.meas (s := ↑t) t.val_nonneg) he, Measure.restrict_map (q.meas (s := ↑t) t.val_nonneg) he,
      Measure.restrict_restrict (p.meas (s := ↑t) t.val_nonneg he),
      Measure.restrict_restrict (q.meas (s := ↑t) t.val_nonneg he)] at K
    exact K

theorem trace_law (p : Brownian P Z z) (q : Brownian Q W z)
    :
    P.map (tracePath Z) = Q.map (tracePath W) := by
  refine ext_of_generate_finite _ (generate (Row n))
    (isPiSystem_piiUnionInter _ (slice_pi (Row n)) _) ?_ ?_
  · intro E he
    have hm : MeasurableSet E := (generate (Row n)).ge _ (MeasurableSpace.measurableSet_generateFrom he)
    rw [Measure.map_apply p.trace_meas hm, Measure.map_apply q.trace_meas hm]
    obtain ⟨T,_,f,hf,rfl⟩ := he
    have h := congrArg (fun μ : Measure (Row n) => μ univ) (p.cylinder q (p.start.trans q.start.symm) hf)
    have hm₁ := p.meas (s := ↑(T.sup id : ℝ≥0)) (T.sup id).val_nonneg
    have hm₂ := q.meas (s := ↑(T.sup id : ℝ≥0)) (T.sup id).val_nonneg
    rw [Measure.map_apply hm₁ MeasurableSet.univ, Measure.map_apply hm₂ MeasurableSet.univ,
      preimage_univ, preimage_univ, Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h
    exact h
  · rw [Measure.map_apply p.trace_meas MeasurableSet.univ,
      Measure.map_apply q.trace_meas MeasurableSet.univ, preimage_univ, preimage_univ,
      measure_univ, measure_univ]

end Brownian

end FlagAreas.Lamperti
