module

public import FlagAreas.Spherical.Feller
public import FlagAreas.Normal.Grid

/-! The Berger Markov property at arbitrary finite stopping times. -/

open Filter Topology MeasureTheory Set Matrix Complex
open FlagAreas.Geometry hiding normalized
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Spherical

open Berger Construction
open scoped FlagAreas.Normal
variable {n : ℕ} {b : ℝ} {z : Row n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {Z : ℝ → Ω → Row n}

open ProbabilityTheory Mixture
open scoped ENNReal
variable [IsProbabilityMeasure P] {s t : ℝ} {A : Set Ω}

variable {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 k} {U : ℝ → Γ → Frame n} {r : Fin n}

open FlagAreas.Normal (Known grid_limit tick_nonneg tick_limit rounded rounded_meas)
variable {τ : Ω → ℝ≥0} {g : Row n → ℂ}

omit [IsProbabilityMeasure P] in
theorem stopped_meas (p : Diffusion b P ℱ Z) (hτ : Known ℱ τ univ) (ht : 0 ≤ t) :
    AEMeasurable (fun x => Z (τ x+t) x) P := by
  apply aemeasurable_of_tendsto_metrizable_ae' (f := fun k x => Z (rounded τ k x+t) x)
    (fun k => (rounded_meas hτ (f := fun s => Z (s+t))
      (fun _ hs => p.meas (add_nonneg hs ht)) k).aemeasurable)
  filter_upwards [p.paths] with x hx
  apply (hx.1 (τ x+t) (add_nonneg (τ x).val_nonneg ht)).tendsto.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨(tick_limit (τ x)).add_const t,
    .of_forall fun _ => add_nonneg (tick_nonneg _ _) ht⟩

theorem Driver.strong (q : Driver b Q 𝒢 U) (r : Fin n) (p : Diffusion b P ℱ Z)
    (hτ : Known ℱ τ univ) (ha : Known ℱ τ A) (t : ℝ≥0) (hg : Continuous g) :
    (∫ x in A, g (Z (τ x+t : ℝ≥0) x) ∂P) =
      ∫ x in A, heat r Q U t g (Z (τ x) x) ∂P := by
  let c (z : Row n) := Metric.column r (sectionFrame r z)
  have hc : Measurable c := (Metric.column_cont r).measurable.comp (section_meas r)
  have he (z : Row n) : OnSphere (c z) := weights_sum (flipFrame (sectionFrame r z)) r
  have H := q.feller r t hg
  obtain ⟨C,hC⟩ := sphere_compact.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨D,hD⟩ := sphere_compact.exists_bound_of_continuousOn H
  have left := grid_limit hτ ha (P := P) (f := fun s x => g (c (Z (s+t) x)))
    (fun s hs => hg.measurable.comp (hc.comp (p.meas (add_nonneg hs t.val_nonneg))))
    (fun _ _ _ => hC _ (he _))
    (p.paths.mono fun _ hx => (hg.comp_continuousOn
      (hx.1.comp (f := fun s : ℝ => s+t) (by fun_prop)
        fun _ hs => add_nonneg hs t.val_nonneg)).congr fun s hs =>
          congrArg g (section_spec r (hx.2 _ (add_nonneg hs t.val_nonneg))))
  have right := grid_limit hτ ha (P := P) (f := fun s x => heat r Q U t g (c (Z s x)))
    (fun _ hs => (q.heat_meas r t hg).comp (hc.comp (p.meas hs)))
    (fun _ _ _ => hD _ (he _))
    (p.paths.mono fun _ hx => (H.comp hx.1 (fun _ hs => hx.2 _ hs)).congr fun s hs =>
      congrArg _ (section_spec r (hx.2 s hs)))
  have eq (a : Ω → ℝ≥0) : ∀ᵐ x ∂P, c (Z (a x) x) = Z (a x) x :=
    p.paths.mono fun x hx => section_spec r (hx.2 _ (a x).val_nonneg)
  have L (a : Ω → ℝ≥0) (E : Set Ω) : (∫ x in E, g (c (Z (a x+t) x)) ∂P) =
      ∫ x in E, g (Z (a x+t : ℝ≥0) x) ∂P :=
    integral_congr_ae (ae_restrict_of_ae ((eq (fun x => a x+t)).mono fun _ h => congrArg g h))
  have K (a : Ω → ℝ≥0) (E : Set Ω) : (∫ x in E, heat r Q U t g (c (Z (a x) x)) ∂P) =
      ∫ x in E, heat r Q U t g (Z (a x) x) ∂P :=
    integral_congr_ae (ae_restrict_of_ae ((eq a).mono fun _ h => congrArg _ h))
  rw [← L τ,← K τ]
  apply tendsto_nhds_unique left
  refine right.congr (fun k => tsum_congr fun j => ?_)
  let a : ℝ≥0 := ⟨Normal.tick k j,tick_nonneg _ _⟩
  have h : MeasurableSet[ℱ a] (Normal.sliceAt τ A k j) := by
    have H' := ha.slice k j
    rwa [Real.toNNReal_of_nonneg (tick_nonneg k j)] at H'
  exact (K (fun _ => a) _).trans ((q.markov r p a t h hg).symm.trans (L (fun _ => a) _).symm)


theorem Driver.strong_transition (q : Driver b Q 𝒢 U) (r : Fin n)
    (p : Diffusion b P ℱ Z) (hτ : Known ℱ τ univ) (ha : Known ℱ τ A) (t : ℝ≥0) :
    (P.restrict A).map (fun x => Z (τ x+t : ℝ≥0) x) =
      (((P.restrict A).map (fun x => Z (τ x) x)).prod Q).map (fun w => run r U w.1 w.2 t) := by
  have hm : AEMeasurable (fun x => Z (τ x) x) P := by
    simpa only [add_zero] using stopped_meas p hτ (t := 0) le_rfl
  have ht : AEMeasurable (fun x => Z (τ x+t : ℝ≥0) x) P := by
    exact stopped_meas p hτ (t := (t:ℝ)) t.val_nonneg
  apply Measure.ext_of_charFunDual
  funext L
  let f (z : Row n) := Complex.exp ((L z : ℂ) * Complex.I)
  have hf : Continuous f := by unfold f;fun_prop
  have hv := (q.run_meas r).eval (a := t)
  let μ := (P.restrict A).map (fun x => Z (τ x) x)
  have hi : Integrable (fun w : Row n × Γ => f (run r U w.1 w.2 t)) (μ.prod Q) := by
    exact (integrable_const (1 : ℝ)).mono' (hf.measurable.comp hv).aestronglyMeasurable
      (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  erw [charFunDual_apply,charFunDual_apply,integral_map ht.restrict hf.aestronglyMeasurable,
    q.strong r p hτ ha t hf,← integral_map hm.restrict
      (q.heat_meas r t hf).aestronglyMeasurable,integral_map hv.aemeasurable hf.aestronglyMeasurable]
  exact (integral_prod _ hi).symm

end FlagAreas.Spherical
