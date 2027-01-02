module

public import FlagAreas.GlobalHeat.Kernel
public import FlagAreas.Spherical.Strong

/-! The transition density from an arbitrary sphere point after a stopping time. -/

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

def density (b t : ℝ) (z w : Row n) := ENNReal.ofReal (kernel b t z w)

def transition (b t : ℝ) (z : Row n) := (normalized n).withDensity (density b t z)

theorem rotated_law (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hz : OnSphere z) (hv : rotate V z ∈ regularSphere n) :
    transition b t z = (normalized n).withDensity
      (Doob.density b t (rotate V z) ∘ rotate V) := by
  apply withDensity_congr_ae
  have H := Doob.regular_volume (n := n) (by omega)
  have G := H
  rw [← preserves ⟨0,by omega⟩ V] at G
  filter_upwards [H,(ae_map_iff (rotate_cont V).measurable.aemeasurable
    Doob.regular_meas).mp G] with w hw hu
  rw [density,formula hn hb ht hz hw.2 hv hu]
  rfl

theorem law (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (q : Spherical.Driver b Q 𝒢 U) (r : Fin n) (hz : OnSphere z) :
    Q.map (lifted r (sectionFrame r z) U t) = transition b t z := by
  obtain ⟨V,hv,_⟩ := pair (by omega) hz hz
  rw [rotated_law hn hb ht hz hv]
  have H := rotated_start hn hb ht q r (sectionFrame r z) (V := V)
    (by rwa [section_spec r hz])
  rwa [section_spec r hz] at H

theorem strong (hn : 2 ≤ n) (hb : b ≠ 0) {a : ℝ≥0} (ha : 0 < a)
    (p : Diffusion b P ℱ Z) {τ : Ω → ℝ≥0} {A : Set Ω}
    (hτ : Known ℱ τ univ) (hA : Known ℱ τ A)
    {E : Set (Row n)} (hE : MeasurableSet E) :
    (P.restrict A).map (fun x => Z (τ x+a : ℝ≥0) x) E =
      ∫⁻ z, ∫⁻ w in E, density b a z w ∂normalized n
        ∂(P.restrict A).map (fun x => Z (τ x) x) := by
  let r : Fin n := ⟨0,by omega⟩
  obtain ⟨Q,U,q⟩ := driver r b
  have hm : AEMeasurable (fun x => Z (τ x) x) P := by
    simpa only [add_zero] using stopped_meas p hτ (t := 0) le_rfl
  have hs : ∀ᵐ z ∂(P.restrict A).map (fun x => Z (τ x) x), OnSphere z :=
    (ae_map_iff hm.restrict sphere_compact.isClosed.measurableSet).mpr
      (ae_restrict_of_ae (p.paths.mono fun x hx => hx.2 _ (τ x).val_nonneg))
  have hv := (q.run_meas r).eval (a := a)
  simp only [Function.uncurry_def] at hv
  rw [q.strong_transition r p hτ hA a,Measure.map_apply hv hE,Measure.prod_apply (hv hE)]
  apply lintegral_congr_ae
  filter_upwards [hs] with z hz
  have H := law hn hb (show 0 < (a : ℝ) from ha) q r hz
  rw [← withDensity_apply _ hE]
  exact ((Measure.map_apply (q.lifted_diffusion r (sectionFrame r z) |>.meas a.val_nonneg)
    hE).symm.trans (congrArg (fun μ : Measure (Row n) => μ E) H))


theorem mass (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hz : OnSphere z) :
    ∫⁻ w, density b t z w ∂normalized n = 1 := by
  let r : Fin n := ⟨0,by omega⟩
  obtain ⟨Q,U,q⟩ := driver r b
  have H := law hn hb ht q r hz
  rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ,← show _ = (normalized n).withDensity (density b t z) from H,
    Measure.map_apply (q.lifted_diffusion r (sectionFrame r z) |>.meas ht.le) MeasurableSet.univ,
    preimage_univ,measure_univ]

theorem convolution (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hs : 0 < s)
    (hz : OnSphere z) (hy : OnSphere y) :
    (∫⁻ w, density b t z w * density b s w y ∂normalized n) = density b (t+s) z y := by
  obtain ⟨V,hv,hu⟩ := pair (by omega) hz hy
  let r : Fin n := ⟨0,by omega⟩
  have H := Doob.convolution hn hb ht hs hv hu
  rw [Doob.transition,ite_eq_left ⟨ht,hv⟩,lintegral_withDensity_eq_lintegral_mul _
    (Doob.left_meas r.pos _ _ _) (Doob.right_meas r.pos _ _ _)] at H
  rw [density,formula hn hb (add_pos ht hs) hz hy hv hu]
  refine Eq.trans ?_ H
  have hm := (Doob.left_meas r.pos b t (rotate V z)).mul
    (Doob.right_meas r.pos b s (rotate V y))
  conv_rhs => rw [← preserves r V]
  rw [lintegral_map hm (rotate_cont V).measurable]
  have G := Doob.regular_volume r.pos
  rw [← preserves r V] at G
  apply lintegral_congr_ae
  filter_upwards [Doob.regular_volume r.pos,(ae_map_iff (rotate_cont V).measurable.aemeasurable
    Doob.regular_meas).mp G] with w hw ha
  rw [density,density,formula hn hb ht hz hw.2 hv ha,formula hn hb hs hw.2 hy ha hu]
  rfl

end FlagAreas.GlobalHeat
