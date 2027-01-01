module

public import FlagAreas.Period.Radial

/-! Composition through the intermediate radius. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Period

variable {n : ℕ} {x y z : Coord n} {b t s : ℝ}

variable {μ : Measure (Coord n)}

def radialTerm (b t s : ℝ) (x y v : Coord n) (k : WindingIndex n) (z : Coord n) :=
  coefficient b t x z k * coefficient b s z y k * mFourier (-k) (wrap v)

theorem term_meas (hn : 0 < n) (b t s : ℝ) (x y v : Coord n) (k : WindingIndex n) :
    Measurable (radialTerm b t s x y v k) :=
  ((coeff_meas hn b t measurable_const measurable_id k).mul
    (coeff_meas hn b s measurable_id measurable_const k)).mul measurable_const

theorem term_bound (hn : 2 ≤ n) (ht : 0 < t) (hs : 0 < s) (hx : inside x)
    (hy : inside y) (hz : inside z) (b : ℝ) (v : Coord n) (k : WindingIndex n) :
    ‖radialTerm b t s x y v k z‖ ≤ Winding.envelope b t (frequency k) *
      (transition 0 x z t * transition 0 z y s) := by
  rw [radialTerm,norm_mul,char_norm,mul_one,norm_mul]
  have he : Winding.envelope b s (frequency k) ≤ 1 := by
    unfold Winding.envelope Berger.floorRate
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h := (coefficient_bound hn hs hz hy b k).trans
    (mul_le_of_le_one_right (transition_pos hn _ hz.simplex hy.simplex hs).le he)
  apply (mul_le_mul (coefficient_bound hn ht hx hz b k) h (norm_nonneg _)
    (mul_nonneg (transition_pos hn _ hx.simplex hz.simplex ht).le (Real.exp_pos _).le)).trans
  exact le_of_eq (by ring)

theorem middle_integral (ref : Reference μ) (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hs : 0 < s) (hx : inside x) (hy : inside y) (v : Coord n) :
    Integrable (middle b t s x y v) (law 0 μ) ∧
      ∫ z, middle b t s x y v z ∂law 0 μ = wrapped b (t+s) x y (wrap v) := by
  let F := radialTerm b t s x y v
  let g (z : Coord n) := transition 0 x z t * transition 0 z y s
  let c (k : WindingIndex n) := Winding.envelope b t (frequency k)
  have hi : Integrable g (law 0 μ) := .of_integral_ne_zero
    ((closed_semigroup ref hn _ hx.simplex hy.simplex ht hs).trans_ne
      (transition_pos hn _ hx.simplex hy.simplex (add_pos ht hs)).ne')
  have hc : Summable c := envelope_sum n hb ht
  have hm (k : WindingIndex n) : Measurable (F k) := term_meas (by omega) _ _ _ _ _ _ _
  have H : ∀ᵐ z ∂law 0 μ, ∀ k, ‖F k z‖ ≤ c k * g z :=
    (ref.law_inside 0).mono fun _ hz => term_bound hn ht hs hx hy hz b v
  have he : middle b t s x y v =ᵐ[law 0 μ] fun z => ∑' k, F k z :=
    (ref.law_inside 0).mono fun _ hz => middle_series hn hb ht hs hx hy hz v
  constructor
  · refine Integrable.congr ?_ he.symm
    apply (hi.const_mul (∑' k, c k)).mono'
      (Measurable.tsum hm).aestronglyMeasurable
    filter_upwards [H] with z hz
    have H' := hc.mul_right (g z)
    have hF := (Summable.of_norm_bounded H' hz).norm
    rw [← tsum_mul_right]
    exact (norm_tsum_le_tsum_norm hF).trans (hF.tsum_le_tsum hz H')
  · rw [integral_congr_ae he,integrate_fourier hi hc (fun k => (hm k).aestronglyMeasurable) H]
    unfold wrapped series
    refine tsum_congr fun k => ?_
    unfold F radialTerm
    rw [integral_mul_const,coefficient_comp ref hn ht hs hx hy]

end FlagAreas.Period
