module

public import FlagAreas.Spherical.Entrance
public import FlagAreas.Doob.Conditional

/-! Equivalence to volume after every positive time, with arbitrary initial distribution. -/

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

open ProbabilityTheory
open Surface (normalized regularSphere)
variable [IsProbabilityMeasure P] {s t : ℝ} {A : Set Ω}

theorem regular (hn : 0 < n) (p : Diffusion b P ℱ Z) (hs : 0 < s) :
    ∀ᵐ ω ∂P, Z s ω ∈ regularSphere n := by
  filter_upwards [entrance hn p,p.paths] with ω hw hp
  exact ⟨fun i => pow_pos (norm_pos_iff.mpr (hw s hs i)) _,hp.2 s hs.le⟩

theorem past_law (hn : 2 ≤ n) (hb : b ≠ 0) (p : Diffusion b P ℱ Z)
    (hs : 0 < s) (hst : s < t) (ha : MeasurableSet[ℱ s.toNNReal] A) :
    (P.restrict A).map (Z t) =
      Doob.stepKernel hn b (t-s) ∘ₘ ((P.restrict A).map (Z s)) := by
  have H := Doob.propagate hn hb p.toMoments hs.le (sub_nonneg.mpr hst.le) ha
    (regular (by omega) p hs)
  rwa [add_sub_cancel] at H

theorem past_null (hn : 2 ≤ n) (hb : b ≠ 0) (p : Diffusion b P ℱ Z)
    (hs : 0 < s) (hst : s < t) (ha : MeasurableSet[ℱ s.toNNReal] A) (hA : P A ≠ 0)
    {E : Set (Row n)} (hE : MeasurableSet E) :
    P (Z t ⁻¹' E ∩ A) = 0 ↔ normalized n E = 0 := by
  let μ := (P.restrict A).map (Z s)
  have hm := p.meas hs.le
  have hμ : μ univ ≠ 0 := by
    unfold μ
    rwa [Measure.map_apply hm MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ]
  have : NeZero μ := ⟨fun h => hμ (by rw [h];simp)⟩
  have H : ∀ᵐ w ∂μ, w ∈ regularSphere n :=
    (ae_map_iff hm.aemeasurable Doob.regular_meas).mpr
      (ae_restrict_of_ae (regular (by omega) p hs))
  have ht := p.meas (hs.trans hst).le
  rw [← Measure.restrict_apply (ht hE),← Measure.map_apply ht hE,past_law hn hb p hs hst ha]
  let K := Doob.stepKernel hn b (t-s)
  erw [Measure.bind_apply hE K.aemeasurable,lintegral_eq_zero_iff (K.measurable_coe hE)]
  constructor
  · intro h
    obtain ⟨w,hw,h'⟩ := (H.and h).exists
    exact (Doob.transition_null hn hb (sub_pos.mpr hst) hw E).mp h'
  intro h
  exact H.mono fun _ hw => (Doob.transition_null hn hb (sub_pos.mpr hst) hw E).mpr h

theorem null_iff (hn : 2 ≤ n) (hb : b ≠ 0) (p : Diffusion b P ℱ Z)
    (ht : 0 < t) {E : Set (Row n)} (hE : MeasurableSet E) :
    P (Z t ⁻¹' E) = 0 ↔ normalized n E = 0 := by
  simpa only [inter_univ] using past_null hn hb p (half_pos ht) (half_lt_self ht)
    MeasurableSet.univ (by simp) hE


theorem volume_open (hn : 0 < n) (hz : OnSphere z)
    {E : Set (Row n)} (hE : IsOpen E) (he : z ∈ E) : 0 < normalized n E := by
  let r : Fin n := ⟨0,hn⟩
  obtain ⟨U,hU⟩ := completion r hz
  rw [← Metric.column_law r,Measure.map_apply (Metric.column_cont r).measurable hE.measurableSet]
  apply (hE.preimage (Metric.column_cont r)).measure_pos (Normal.haar n)
  exact ⟨flipFrame U,show U r ∈ E from hU.symm ▸ he⟩

theorem irreducible (hn : 2 ≤ n) (hb : b ≠ 0) (p : Diffusion b P ℱ Z)
    (hs : 0 ≤ s) (hst : s < t) (ha : MeasurableSet[ℱ s.toNNReal] A) (hA : P A ≠ 0)
    (hz : OnSphere z) {E : Set (Row n)} (hE : IsOpen E) (he : z ∈ E) :
    0 < P (Z t ⁻¹' E ∩ A) := by
  obtain ⟨u,hu,hut⟩ := exists_between hst
  exact pos_iff_ne_zero.mpr (mt (past_null hn hb p (hs.trans_lt hu) hut
    (ℱ.mono (Real.toNNReal_mono hu.le) _ ha) hA hE.measurableSet).mp
    (volume_open (by omega) hz hE he).ne')

end FlagAreas.Spherical
