module

public import FlagAreas.SkewProduct.Derivative

/-! Recovering the matrix martingale problem from its forward equations. -/

open FlagAreas.Berger FlagAreas.Construction
open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.SkewProduct

section

variable {E : Type*} [TopologicalSpace E]


variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → E}
    {F G : E → ℂ} {s t : ℝ}

structure Regular (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (U : ℝ → Ω → E) : Prop where
  seen : ∀ F : E → ℂ, Continuous F → ∀ t : ℝ≥0, Measurable[ℱ t] fun x => F (U t x)
  paths : ∀ᵐ x ∂P, ContinuousOn (fun t => U t x) (Ici 0)

def eval (U : ℝ → Ω → E) (F : E → ℂ) (t : ℝ) (x : Ω) := F (U t x)

theorem eval_adapted (p : Regular P ℱ U) (hf : Continuous F)
    (ht : 0 ≤ t) (hs : t ≤ s) : Measurable[ℱ s.toNNReal] (eval U F t) := by
  have H := p.seen F hf t.toNNReal
  rw [Real.coe_toNNReal _ ht] at H
  exact H.mono
    (ℱ.mono (Real.toNNReal_mono hs)) le_rfl

theorem eval_meas (p : Regular P ℱ U) (hf : Continuous F) (ht : 0 ≤ t) :
    Measurable (eval U F t) := (eval_adapted p hf ht le_rfl).mono (ℱ.le _) le_rfl

theorem comp_meas (p : Regular P ℱ U) (h : ∀ x, ContinuousOn (fun r => U r x) (Ici 0))
    (hf : Continuous F) (hg : Continuous G) (t : ℝ≥0) :
    StronglyMeasurable[ℱ t] (compensated (eval U F) (eval U G) t) := by
  let c (u : ℝ) := min (max u 0) (t:ℝ)
  have hc : Continuous c := by unfold c; fun_prop
  have hn : ∀ u, 0 ≤ c u := fun u => le_min (le_max_right _ _) t.val_nonneg
  have hm (u : ℝ) : Measurable[ℱ t] (eval U G (c u)) := by
    have H := eval_adapted p hg (hn u) (min_le_right _ (t:ℝ))
    rw [Real.toNNReal_coe] at H
    exact H
  have ht := eval_adapted p hf (s := ↑t) (t := ↑t) t.val_nonneg le_rfl
  rw [Real.toNNReal_coe] at ht
  have he : compensated (eval U F) (eval U G) t =
      fun x => eval U F t x - ∫ u in Ioc (0:ℝ) t, eval U G (c u) x := by
    funext x
    unfold compensated accumulated
    rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ t from t.val_nonneg)]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    simp [c,hu.1.le,hu.2]
  rw [he]
  let _ := ℱ t
  have H : Measurable (Function.uncurry (fun u x => eval U G (c u) x)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun x => hg.comp ((h x).comp_continuous hc hn)) hm
  exact ht.stronglyMeasurable.sub
    (H.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc 0 (t:ℝ))))

variable [CompactSpace E] [IsProbabilityMeasure P]

theorem mean_cont (p : Regular P ℱ U) (hf : Continuous F) (A : Set Ω) :
    ContinuousOn (fun t => ∫ x in A, eval U F t x ∂P) (Ici 0) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact continuousOn_of_dominated (bound := fun _ => C) (F := eval U F)
    (fun _ ht => (eval_meas p hf ht).aestronglyMeasurable)
    (fun _ _ => Eventually.of_forall fun _ => hC _ (mem_univ _))
    (integrable_const _) (ae_restrict_of_ae (p.paths.mono fun _ hx => hf.comp_continuousOn hx))

theorem comp_int (p : Regular P ℱ U) (h : ∀ x, ContinuousOn (fun r => U r x) (Ici 0))
    (hf : Continuous F) (hg : Continuous G) (ht : 0 ≤ t) (A : Set Ω) :
    Integrable (compensated (eval U F) (eval U G) t) (P.restrict A) ∧
    (∫ x in A, compensated (eval U F) (eval U G) t x ∂P) =
      (∫ x in A, eval U F t x ∂P) - ∫ u in (0:ℝ)..t, ∫ x in A, eval U G u x ∂P := by
  let f (u : ℝ) := eval U G (max u 0)
  have hc : ∀ x, Continuous (fun u => f u x) := fun x =>
    hg.comp ((h x).comp_continuous (continuous_id.max continuous_const) fun u => le_max_right u 0)
  have hm : ∀ u, Measurable (f u) := fun u => eval_meas p hg (le_max_right u 0)
  have hi : Integrable (Function.uncurry f) ((volume.restrict (Ioc 0 t)).prod (P.restrict A)) := by
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    exact Integrable.of_bound (measurable_uncurry_of_continuous_of_measurable hc hm
      ).aestronglyMeasurable C (Eventually.of_forall fun _ => hC _ (mem_univ _))
  have hfi : Integrable (eval U F t) (P.restrict A) := by
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact Integrable.of_bound (eval_meas p hf ht).aestronglyMeasurable C
      (Eventually.of_forall fun _ => hC _ (mem_univ _))
  have he : compensated (eval U F) (eval U G) t =
      fun x => eval U F t x - ∫ u in Ioc 0 t, f u x := by
    funext x
    simp only [compensated,accumulated,intervalIntegral.integral_of_le ht,f]
  rw [he]
  have hir : Integrable (fun x => ∫ u in Ioc 0 t, f u x) (P.restrict A) := hi.integral_prod_right
  refine ⟨hfi.sub hir,?_⟩
  rw [integral_sub hfi hir,← integral_integral_swap hi,intervalIntegral.integral_of_le ht]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  simp only [f,max_eq_left hu.1.le]

theorem fair (p : Regular P ℱ U) (h : ∀ x, ContinuousOn (fun r => U r x) (Ici 0))
    (hf : Continuous F) (hg : Continuous G)
    (hd : ∀ s : ℝ≥0, ∀ A, MeasurableSet[ℱ s] A → ∀ r : ℝ, s < r →
      HasDerivAt (fun u => ∫ x in A, eval U F u x ∂P) (∫ x in A, eval U G r x ∂P) r) :
    Fair P ℱ (compensated (eval U F) (eval U G)) := by
  refine ⟨comp_meas p h hf hg,fun t => ?_,?_⟩
  · simpa only [Measure.restrict_univ] using! (comp_int p h hf hg t.val_nonneg univ).1
  intro s t hst A ha
  have hs : (0:ℝ) ≤ s := s.val_nonneg
  have ht : (0:ℝ) ≤ t := t.val_nonneg
  have hst' : (s:ℝ) ≤ t := hst
  let f (u : ℝ) := ∫ x in A, eval U F u x ∂P
  let g (u : ℝ) := ∫ x in A, eval U G u x ∂P
  have H (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable g volume a b :=
    ((mean_cont p hg A).mono (fun _ (hx : _ ∈ Icc a b) => ha.trans hx.1)).intervalIntegrable_of_Icc hab
  have E : (∫ u in (s:ℝ)..t, g u) = f t - f s := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst'
      ((mean_cont p hf A).mono fun _ hu => hs.trans hu.1)
    · exact fun u hu => (hd s A ha u hu.1).hasDerivWithinAt
    · exact H _ _ hs hst'
  rw [(comp_int p h hf hg hs A).2,(comp_int p h hf hg ht A).2]
  change f s - (∫ u in (0:ℝ)..s, g u) = f t - (∫ u in (0:ℝ)..t, g u)
  rw [← intervalIntegral.integral_add_adjacent_intervals (H _ _ le_rfl hs) (H _ _ hs hst'),E]
  abel

end

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n}

theorem frame_regular (p : ContinuousFrame P ℱ U) : Regular P ℱ U :=
  ⟨fun F hf t => @frame_eval n Ω (ℱ t) (U t) (p.entry t) F hf,p.paths⟩

variable [IsProbabilityMeasure P] {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 k} {V : ℝ → Γ → Frame 1}
    {S : Finset (Fin n)} {i : Fin n}

omit m k in
theorem turned_paths (i : Fin n) (hu : ∀ x, ContinuousOn (fun r => U r x) (Ici 0))
    (hv : ∀ y, ContinuousOn (fun r => V r y) (Ici 0)) (z : Ω × Γ) :
    ContinuousOn (fun r => turned i U V r z) (Ici 0) :=
  (turn_cont i).comp_continuousOn ((hu z.1).prodMk (hv z.2))

theorem turned_problem (p : ContinuousFrame P ℱ U) (q : ContinuousFrame Q 𝒢 V)
    (hu : ∀ x, ContinuousOn (fun r => U r x) (Ici 0))
    (hv : ∀ y, ContinuousOn (fun r => V r y) (Ici 0))
    (hp : MatrixProblem (partialDir S) P ℱ U) (hq : MatrixProblem direction Q 𝒢 V)
    (hi : i ∉ S) :
    MatrixProblem (partialDir (Insert.insert i S)) (P.prod Q) (together ℱ 𝒢) (turned i U V) := by
  intro f hf
  apply Fair.localTest
  refine fair (frame_regular (turned_cont p q)) (turned_paths i hu hv) (hf.continuous.comp continuous_subtypeVal)
    (matrixOperator_continuous _ hf) ?_
  intro s A ha t ht
  exact turn_deriv p q hp hq hi hf (s := ↑s) s.val_nonneg (by rw [Real.toNNReal_coe]; exact ha) ht

end FlagAreas.SkewProduct
