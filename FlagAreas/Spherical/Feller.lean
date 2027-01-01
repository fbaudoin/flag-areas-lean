module

public import FlagAreas.Spherical.Future

/-! Continuity of the Berger semigroup by descent from the compact frame space. -/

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

def project (r : Fin n) (V : Frame n) : {z : Row n // OnSphere z} :=
  ⟨Metric.column r V,weights_sum (flipFrame V) r⟩

theorem onto (r : Fin n) : Topology.IsQuotientMap (project r) := by
  apply Topology.IsQuotientMap.of_surjective_continuous
  · intro z
    exact ⟨sectionFrame r z.val,Subtype.ext (section_spec r z.property)⟩
  exact (Metric.column_cont r).subtype_mk _

def lifted (r : Fin n) (V : Frame n) (U : ℝ → Γ → Frame n) (t : ℝ) (y : Γ) :=
  Metric.column r (V * U t y)

omit [IsProbabilityMeasure Q] in
theorem Driver.lifted_diffusion (q : Driver b Q 𝒢 U) (r : Fin n) (V : Frame n) :
    Diffusion b Q 𝒢 (lifted r V U) := by
  have H : Model b Q 𝒢 (flipPath (shifted V U)) :=
    ⟨flip_cont (shifted_cont V q.cont),shifted_problem V q.problem⟩
  exact H.diffusion r

theorem Driver.independent (q : Driver b Q 𝒢 U) (r : Fin n) {V W : Frame n}
    (h : Metric.column r V = Metric.column r W) :
    Q.map (tracePath (lifted r V U)) = Q.map (tracePath (lifted r W U)) := by
  apply (q.lifted_diffusion r V).law (q.lifted_diffusion r W)
  apply Measure.map_congr
  filter_upwards [q.init] with y hy
  simp only [lifted,hy,mul_one,h]

def heat (r : Fin n) (Q : Measure Γ) (U : ℝ → Γ → Frame n) (t : ℝ≥0)
    (g : Row n → ℂ) (z : Row n) := ∫ y, g (run r U z y t) ∂Q

variable {g : Row n → ℂ}

theorem Driver.heat_lift (q : Driver b Q 𝒢 U) (r : Fin n) (t : ℝ≥0) (hg : Continuous g)
    (V : Frame n) :
    heat r Q U t g (Metric.column r V) = ∫ y, g (lifted r V U t y) ∂Q := by
  have H := q.independent r (section_spec r (z := Metric.column r V)
    (weights_sum (flipFrame V) r))
  have hm := hg.measurable.comp (measurable_pi_apply t (X := fun _ : ℝ≥0 => Row n))
  have he := congrArg (fun μ => ∫ x, g (x t) ∂μ) H
  erw [integral_map (q.lifted_diffusion r _).toMoments.trace_meas.aemeasurable
    hm.aestronglyMeasurable,integral_map (q.lifted_diffusion r _).toMoments.trace_meas.aemeasurable
    hm.aestronglyMeasurable] at he
  exact he

theorem Driver.feller (q : Driver b Q 𝒢 U) (r : Fin n) (t : ℝ≥0) (hg : Continuous g) :
    ContinuousOn (heat r Q U t g) {z | OnSphere z} := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply (onto r).continuous_iff.mpr
  change Continuous (fun V => heat r Q U t g (Metric.column r V))
  simp_rw [q.heat_lift r t hg]
  obtain ⟨C,hC⟩ := sphere_compact.exists_bound_of_continuousOn hg.continuousOn
  apply continuous_of_dominated (bound := fun _ => C)
  · intro V
    exact (hg.measurable.comp ((q.lifted_diffusion r V).meas t.val_nonneg)).aestronglyMeasurable
  · intro V
    exact .of_forall fun y => hC _ (weights_sum (flipFrame (V * U t y)) r)
  · exact integrable_const _
  exact .of_forall fun _ => (hg.comp (Metric.column_cont r)).comp (continuous_id.mul continuous_const)


theorem Driver.heat_meas (q : Driver b Q 𝒢 U) (r : Fin n) (t : ℝ≥0)
    (hg : Continuous g) : Measurable (heat r Q U t g) :=
  (hg.measurable.comp ((q.run_meas r).eval (a := t))).stronglyMeasurable.integral_prod_right'.measurable

theorem Driver.markov (q : Driver b Q 𝒢 U) (r : Fin n) (p : Diffusion b P ℱ Z)
    (a t : ℝ≥0) (ha : MeasurableSet[ℱ a] A) (hg : Continuous g) :
    (∫ x in A, g (Z (a+t : ℝ≥0) x) ∂P) =
      ∫ x in A, heat r Q U t g (Z a x) ∂P := by
  let μ := (P.restrict A).map (Z a)
  have hm := (q.run_meas r).eval (a := t)
  have H : Integrable (fun w : Row n × Γ => g (run r U w.1 w.2 t)) (μ.prod Q) := by
    obtain ⟨C,hC⟩ := sphere_compact.exists_bound_of_continuousOn hg.continuousOn
    exact (integrable_const C).mono' (hg.measurable.comp hm).aestronglyMeasurable
      (.of_forall fun w => hC _ (weights_sum (flipFrame (sectionFrame r w.1 * U t w.2)) r))
  erw [← integral_map (p.meas (a+t).val_nonneg).aemeasurable hg.measurable.aestronglyMeasurable,
    q.at_time r p a t ha,← integral_map (p.meas a.val_nonneg).aemeasurable
      (q.heat_meas r t hg).aestronglyMeasurable]
  erw [integral_map hm.aemeasurable hg.measurable.aestronglyMeasurable]
  exact integral_prod _ H

end FlagAreas.Spherical
