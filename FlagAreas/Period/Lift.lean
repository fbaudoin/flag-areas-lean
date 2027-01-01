module

public import FlagAreas.Period.Series

/-! Transporting the periodization identity from Haar to Lebesgue measure. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Period

variable {n : ℕ} {x y : Coord n} {b t : ℝ}

theorem cell_preserving (k : WindingIndex n) :
    MeasurePreserving wrap (volume.restrict (cell k)) volume := by
  refine ⟨(wrap_cont n).measurable,?_⟩
  ext s hs
  rw [Measure.map_apply (wrap_cont n).measurable hs]
  let a := corner n + grid k
  have he : cell k = {v : Coord n | ∀ i, v i ∈ Ioc (a i) (a i+1)} := by
    ext v
    apply forall_congr'
    intro i
    simp only [mem_Ioc,a,Pi.add_apply]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have H := lintegral_preimage (s.indicator fun _ => (1:ENNReal)) a
  change _ = ∫⁻ v in _, s.indicator (fun _ => (1:ENNReal)) (wrap v) at H
  simp only [← indicator_comp_right,lintegral_indicator hs,
    lintegral_indicator ((wrap_cont n).measurable hs),lintegral_const,one_mul,
    Measure.restrict_apply,MeasurableSet.univ,univ_inter] at H
  rw [he]
  simpa [Measure.restrict_apply (show MeasurableSet (wrap ⁻¹' s) from (wrap_cont n).measurable hs)]
    using H.symm

theorem wrap_ae {p : Torus n → Prop} (hp : ∀ᵐ u, p u) : ∀ᵐ v : Coord n, p (wrap v) := by
  have H : ∀ᵐ v ∂volume.restrict (⋃ k : WindingIndex n, cell k), p (wrap v) :=
    (ae_restrict_iUnion_iff _ _).mpr fun k => (cell_preserving k).quasiMeasurePreserving.ae hp
  simpa [cells_cover] using H

theorem summable_ae {f : Coord n → ℝ} (hc : Continuous f) (hi : Integrable f)
    (hp : ∀ v, 0 ≤ f v) :
    ∀ᵐ u : Torus n, Summable (fun k : WindingIndex n => f (repr u + grid k)) := by
  let G (k : WindingIndex n) (u : Torus n) := ENNReal.ofReal (f (repr u + grid k))
  have hm (k : WindingIndex n) : Measurable (G k) :=
    (hc.measurable.comp ((repr_meas n).add measurable_const)).ennreal_ofReal
  have he (k : WindingIndex n) : (∫⁻ u, G k u) = ENNReal.ofReal (∫ u : Torus n, f (repr u + grid k)) :=
    (ofReal_integral_eq_lintegral_ofReal (shift_int hc k) (.of_forall fun _ => hp _)).symm
  have H : (∫⁻ u, ∑' k, G k u) ≠ ⊤ := by
    rw [lintegral_tsum (fun k => (hm k).aemeasurable)]
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => hp _)
      (unfold_sum hi).summable]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum hm) H] with u hu
  simpa only [G,ENNReal.toReal_ofReal (hp _)] using ENNReal.summable_toReal hu.ne

theorem lattice_ae (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (hy : inside y) :
    ∀ᵐ v : Coord n, HasSum (fun k : WindingIndex n => turns b t x y (v + grid k))
      (wrapped b t x y (wrap v)).re := by
  filter_upwards [wrap_ae (wrapped_ae hn hb ht hx hy),
    wrap_ae (summable_ae (turns_cont hn hb ht hx hy) (turns_int hn hb ht hx hy)
      (turns_nonneg hn hb ht hx hy))] with v he hh
  rw [← he,Complex.ofReal_re,fold]
  have H := (Equiv.addLeft (index v)).hasSum_iff.mpr hh.hasSum
  have h (k : WindingIndex n) : repr (wrap v) + grid (Equiv.addLeft (index v) k) = v + grid k := by
    rw [show grid (Equiv.addLeft (index v) k) = grid (index v) + grid k by
      ext i;simp [grid],← add_assoc,repr_index]
  simpa only [Function.comp_def,h] using H

end FlagAreas.Period
