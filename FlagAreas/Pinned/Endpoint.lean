module

public import FlagAreas.Loop.Main

/-! The lifted endpoint law relative to the product reference measure. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Pinned

open FlagAreas.Period ProbabilityTheory

variable {n : ℕ} {x y v : Coord n} {b t ε : ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Coord n} {Z : Ω → State n} {F : State n → Coord n → ℂ}
    {Q : ℝ → ProbabilityMeasure (Coord n)} {μ : Measure (Coord n)}

open Loop

theorem lifted_law (ref : Reference μ) (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (H : Winding.Exact b t x Q F) (p : Winding.Estimate P X Z F b t)
    (hQ : (Q t : Measure _) = P.map X) :
    P.map (fun ω => (X ω,revolutions (Z ω))) =
      ((law 0 μ).prod volume).withDensity
        (fun z => ENNReal.ofReal (turns b t x z.1 z.2)) := by
  have hn' : 0 < n := by omega
  have := ref.probability 0 hn'
  have hm := (turns_meas (α := Coord n × Coord n) (X := fun _ => x)
    hn' b t measurable_const measurable_fst measurable_snd)
  apply Measure.ext_prod
  intro D S hd hs
  have hg : Measurable (fun y => ∫ v in S, turns b t x y v) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  have hi : Integrable (fun y => ∫ v in S, turns b t x y v) (law 0 μ) := by
    refine (q_integrable ref H.1 hn' hx.simplex ht).mono' hg.aestronglyMeasurable ?_
    filter_upwards [ref.law_inside 0] with y hy
    have hg' := turns_nonneg hn hb ht hx hy
    rw [Real.norm_of_nonneg (integral_nonneg hg'),expansion H.1 hn' hx.simplex hy.simplex ht,
      ← turns_mass hn hb ht hx hy]
    exact setIntegral_le_integral (turns_int hn hb ht hx hy) (.of_forall hg')
  rw [Measure.map_apply (f := fun ω => (X ω,revolutions (Z ω))) (p.radial.prodMk ((revolutions_cont n).measurable.comp p.angle))
    (hd.prod hs),withDensity_apply _ (hd.prod hs),← Measure.prod_restrict,
    lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  change P (X ⁻¹' D ∩ (revolutions ∘ Z) ⁻¹' S) = _
  rw [← ofReal_measureReal (μ := P),rectangle ref hn hb ht hx H p hQ hs hd,
    ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (ae_restrict_of_ae ((ref.law_inside 0).mono fun _ hy =>
        integral_nonneg (turns_nonneg hn hb ht hx hy)))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (ref.law_inside 0)] with y hy
  exact ofReal_integral_eq_lintegral_ofReal (turns_int hn hb ht hx hy).integrableOn
    (.of_forall (turns_nonneg hn hb ht hx hy))

end FlagAreas.Pinned
