module

public import FlagAreas.GlobalHeat.Mixing

/-! Uniform event estimates after stopping times. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.GlobalHeat

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

open Bridge Spectral
open scoped FlagAreas.Normal
open Surface (vector polar phase)
variable {w y : Row n} {μ : Measure (Coord n)}


open Spherical
open FlagAreas.Normal (haar)
open Matrix
variable {r : Fin n} {V W : Frame n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {Z : ℝ → Ω → Row n} [IsProbabilityMeasure P]
    {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 k} {U : ℝ → Γ → Frame n}
open FlagAreas.Normal (Known)

theorem density_meas (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) :
    Measurable (Function.uncurry (density (n := n) b t)) :=
  (measurable hn hb ht).ennreal_ofReal

theorem bound_average {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f : α → ℝ} (hf : Measurable f) {D : ℝ}
    (h : ∀ᵐ a ∂ν, 0 ≤ f a ∧ |f a - 1| ≤ D) :
    |(∫⁻ a, ENNReal.ofReal (f a) ∂ν).toReal - ν.real univ| ≤ ν.real univ * D := by
  have H : Integrable (fun a => f a - 1) ν :=
    (integrable_const D).mono' (hf.sub measurable_const).aestronglyMeasurable
      (h.mono fun a ha => by simpa only [Real.norm_eq_abs] using ha.2)
  have hi : Integrable f ν := by
    exact (H.add (integrable_const (1 : ℝ))).congr (.of_forall fun x => sub_add_cancel _ _)
  have L := norm_integral_le_of_norm_le (f := fun a => f a - 1) (integrable_const (μ := ν) D)
    (h.mono fun a ha => by simpa only [Real.norm_eq_abs] using ha.2)
  rw [integral_sub hi (integrable_const _),integral_const,integral_const,smul_eq_mul,smul_eq_mul,
    mul_one,Real.norm_eq_abs,integral_eq_lintegral_of_nonneg_ae (h.mono fun _ ha => ha.1)
      hf.aestronglyMeasurable] at L
  exact L

theorem estimate (hn : 2 ≤ n) (hb : b ≠ 0) {a : ℝ≥0} (ha : 0 < a)
    (p : Diffusion b P ℱ Z) {τ : Ω → ℝ≥0} {A : Set Ω}
    (hτ : Known ℱ τ univ) (hA : Known ℱ τ A)
    {E : Set (Row n)} (hE : MeasurableSet E) {D : ℝ}
    (h : ∀ z y : Row n, OnSphere z → OnSphere y → |kernel b a z y - 1| ≤ D) :
    |P.real ((fun x => Z (τ x+a : ℝ≥0) x) ⁻¹' E ∩ A) - P.real A * (normalized n).real E|
      ≤ P.real A * (normalized n).real E * D := by
  have := Doob.normalized_prob (n := n) (by omega)
  let μ := (P.restrict A).map (fun x => Z (τ x) x)
  let ν := (normalized n).restrict E
  have hm : AEMeasurable (fun x => Z (τ x) x) P := by
    simpa only [add_zero] using stopped_meas p hτ (t := 0) le_rfl
  have hs : ∀ᵐ z ∂μ, OnSphere z :=
    (ae_map_iff hm.restrict sphere_compact.isClosed.measurableSet).mpr
      (ae_restrict_of_ae (p.paths.mono fun x hx => hx.2 _ (τ x).val_nonneg))
  have H := strong hn hb ha p hτ hA hE
  have hv : AEMeasurable (fun x => Z (τ x+a : ℝ≥0) x) P := stopped_meas p hτ a.val_nonneg
  rw [Measure.map_apply_of_aemeasurable hv.restrict hE,Measure.restrict_apply' (by
    have he : A = ⋃ i : ℕ, A ∩ {x | τ x ≤ (i : ℝ≥0)} := by
      ext x
      simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq,exists_and_left]
      exact ⟨fun hx => ⟨hx,exists_nat_ge _⟩,And.left⟩
    rw [he]
    exact MeasurableSet.iUnion fun i => ℱ.le _ _ (hA _))] at H
  have L := bound_average (ν := μ.prod ν) (measurable hn hb (show 0 < (a : ℝ) from ha))
    (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,Measure.quasiMeasurePreserving_snd.ae
        (show ∀ᵐ y ∂ν, OnSphere y from ae_restrict_of_ae (sphere_ae (by omega)))] with u hu hy
      exact ⟨(positive hn hb ha hu hy).le,h _ _ hu hy⟩)
  have he : (μ.prod ν).real univ = P.real A * (normalized n).real E := by
    unfold Measure.real μ ν
    rw [← univ_prod_univ,Measure.prod_prod,Measure.map_apply_of_aemeasurable hm.restrict MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply_univ,Measure.restrict_apply_univ,ENNReal.toReal_mul]
  rw [he] at L
  erw [lintegral_prod _ (measurable (n := n) hn hb (show 0 < (a : ℝ) from ha)).ennreal_ofReal.aemeasurable] at L
  unfold Measure.real
  rw [H]
  exact L


theorem mixing (hn : 2 ≤ n) (hb : b ≠ 0) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ (k : ℕ) (a : ℝ≥0), (k : ℝ)+1 ≤ a →
      ∀ (_p : Diffusion b P ℱ Z) {τ : Ω → ℝ≥0} {A : Set Ω}, Known ℱ τ univ → Known ℱ τ A →
      ∀ E : Set (Row n), MeasurableSet E →
        |P.real ((fun x => Z (τ x+a : ℝ≥0) x) ⁻¹' E ∩ A) - P.real A * (normalized n).real E|
          ≤ P.real A * (normalized n).real E * (q^k * C) := by
  obtain ⟨C,q,hC,hq,hq',h⟩ := geometric hn hb
  refine ⟨C,q,hC,hq,hq',?_⟩
  intro k a ha p τ A hτ hA E hE
  exact estimate hn hb (show 0 < a from NNReal.coe_pos.mp (lt_of_lt_of_le (by positivity) ha))
    p hτ hA hE (h k a ha)

end FlagAreas.GlobalHeat
