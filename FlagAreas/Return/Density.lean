module

public import FlagAreas.GlobalHeat.Events

/-! A continuous density for the endpoint law restricted to a history event. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Return

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

open Bridge Spectral
open scoped FlagAreas.Normal
open Surface (vector polar phase)
variable {w y : Row n} {μ : Measure (Coord n)}


variable {A : Set (Pinned.Path n)} {E : Set (ℝ≥0 → Row n)} {D : Set (Row n)}
    [IsProbabilityMeasure R]
open Doob (Past history observed)


def numerator (b t s : ℝ) (R : Measure (Pinned.Path n)) (A : Set (Pinned.Path n)) (w : Row n) :=
  ∫⁻ γ in A, GlobalHeat.density b (t-s) (position s γ) w ∂R

theorem num_meas (hn : 2 ≤ n) (hb : b ≠ 0) (hst : s < t) (A : Set (Pinned.Path n)) :
    Measurable (numerator b t s R A) := by
  have H := GlobalHeat.density_meas hn hb (sub_pos.mpr hst)
  exact (H.comp (((Doob.pos_meas s).comp measurable_snd).prodMk
    measurable_fst)).lintegral_prod_right'

omit [IsProbabilityMeasure R] in
theorem num_eq (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hst : s < t) (hw : w ∈ regularSphere n) (A : Set (Pinned.Path n)) :
    numerator b t s R A w =
      ∫⁻ γ in A, Doob.density b (t-s) (position s γ) w ∂R := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (Doob.regular_ae p s)] with γ hγ
  rw [GlobalHeat.density,GlobalHeat.regular_formula hn hb (sub_pos.mpr hst) hγ hw]
  rfl

theorem swap (f : Row n → Row n → ℝ≥0∞) (hf : Measurable (Function.uncurry f))
    (s : ℝ) (A : Set (Pinned.Path n)) (D : Set (Row n)) (hn : 0 < n) :
    (∫⁻ γ in A, ∫⁻ y in D, f (position s γ) y ∂normalized n ∂R) =
      ∫⁻ y in D, ∫⁻ γ in A, f (position s γ) y ∂R ∂normalized n := by
  have := Doob.normalized_prob (n := n) hn
  exact lintegral_lintegral_swap (f := fun γ w => f (position s γ) w)
    (hf.comp (((Doob.pos_meas s).comp measurable_fst).prodMk measurable_snd)).aemeasurable

theorem density (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hs : 0 ≤ s) (hst : s < t) (ha : Past s A) :
    (R.restrict A).map (position t) = (normalized n).withDensity (numerator b t s R A) := by
  have hn' : 0 < n := by omega
  have := Doob.normalized_prob (n := n) hn'
  ext E he
  let f := E.indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator he
  have H := Doob.advance_event hn hb p hs hst ha hf
  have he' : (fun γ => f (position t γ)) =
      (position t ⁻¹' E).indicator (fun _ => (1 : ℝ≥0∞)) := rfl
  rw [he',lintegral_indicator (Doob.pos_meas t he),setLIntegral_one] at H
  rw [Measure.map_apply (Doob.pos_meas t) he,H,withDensity_apply _ he]
  have heq (x : Row n) : Doob.advance b (t-s) f x =
      ∫⁻ y in E, Doob.density b (t-s) x y ∂normalized n := by
    rw [Doob.advance,← lintegral_indicator he]
    exact lintegral_congr fun y => by by_cases h : y ∈ E <;> simp [f,h]
  simp_rw [heq]
  rw [swap _ (Doob.density_meas hn' b (t-s)) s A E hn']
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (Doob.regular_volume hn')] with w hw
  exact (num_eq hn hb p hst hw A).symm


open GlobalHeat (sphereSet)

theorem num_cont (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hst : s < t) (A : Set (Pinned.Path n)) :
    ContinuousOn (numerator b t s R A) (sphereSet n) := by
  intro w hw
  obtain ⟨c,C,_,_,_,h⟩ := GlobalHeat.bounds hn hb (sub_pos.mpr hst)
  let F (u : Row n) (γ : Pinned.Path n) := GlobalHeat.density b (t-s) (position s γ) u
  refine tendsto_lintegral_filter_of_dominated_convergence (μ := R.restrict A) (F := F)
    (f := F w) (fun _ => ENNReal.ofReal C) ?_ ?_ ?_ ?_
  · exact .of_forall fun _ =>
      (GlobalHeat.density_meas hn hb (sub_pos.mpr hst)).of_uncurry_right.comp (Doob.pos_meas s)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    filter_upwards [ae_restrict_of_ae (Doob.regular_ae p s)] with γ hγ
    exact ENNReal.ofReal_le_ofReal (h _ _ hγ.2 hu).2
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  filter_upwards [ae_restrict_of_ae (Doob.regular_ae p s)] with γ hγ
  have H := GlobalHeat.continuous hn hb (sub_pos.mpr hst) (position s γ,w) ⟨hγ.2,hw⟩
  have L : Tendsto (fun u => (position s γ,u)) (𝓝[sphereSet n] w)
      (𝓝[sphereSet n ×ˢ sphereSet n] (position s γ,w)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.prodMk continuous_id).continuousWithinAt,
      (show ∀ᶠ u in 𝓝[sphereSet n] w, u ∈ sphereSet n from self_mem_nhdsWithin).mono fun _ h => ⟨hγ.2,h⟩⟩
  have general (f : Row n → Row n → ℝ)
      (hf : ContinuousWithinAt (Function.uncurry f) (sphereSet n ×ˢ sphereSet n) (position s γ,w)) :
      Tendsto (fun u => ENNReal.ofReal (f (position s γ) u)) (𝓝[sphereSet n] w)
        (𝓝 (ENNReal.ofReal (f (position s γ) w))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hf.tendsto.comp L)
  exact general _ H

end FlagAreas.Return
