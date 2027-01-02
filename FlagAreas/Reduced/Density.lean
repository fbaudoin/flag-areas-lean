module

public import FlagAreas.Reduced.Lebesgue

/-! Dirichlet density in the coordinates of §2.2. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral FlagAreas.SimplexJacobi

@[expose] public noncomputable section

namespace FlagAreas.Reduced

open FlagAreas.Koornwinder (rest)
variable {n : ℕ} {u : Shape (n+1)} {x : Coord n}


theorem weight_empty (u : Shape 1) (x : Coord 0) : weight u x = 1 := by
  have H := (Real.Gamma_pos_of_pos (u 0).property).ne'
  simp [weight_eq,sum,H]

theorem lift_empty (x : Coord 0) : lift x = 1 := by
  funext i
  rw [show i = Fin.last 0 by omega,lift_last]
  simp

theorem integral_density (u : Shape (n+1)) {F : Coord (n+1) → ENNReal} (hF : Measurable F) :
    ∫⁻ y, F y ∂distLaw u =
      ∫⁻ x in region n, ENNReal.ofReal (weight u x) * F (lift x) := by
  induction n with
  | zero =>
    have hv : (volume : Measure (Coord 0)) = Measure.dirac 0 :=
      Measure.pi_of_empty (fun _ => volume) _
    have hr : region 0 = univ := by ext; simp [region]
    simp [distLaw,hv,hr,weight_empty,lift_empty]
  | succ n ih =>
    have H : Measurable (fun p : ℝ × Coord (n+1) => F (splitPoint p)) := hF.comp split_meas
    rw [distLaw,lintegral_map hF split_meas,lintegral_prod _ H.aemeasurable,
      region_integral (by fun_prop),segmentLaw,
      lintegral_withDensity_eq_lintegral_mul _ (by unfold Jacobi.density;fun_prop)
        H.lintegral_prod_right']
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    simp only [Pi.mul_apply]
    have hm : Measurable (fun q : Coord (n+1) => F (splitPoint (z,q))) :=
      H.comp (measurable_const.prodMk measurable_id)
    have hsp := split_meas (n := n+1)
    rw [ih (rest u) hm,← lintegral_const_mul _ (by fun_prop)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (region_meas n)] with x hx
    rw [lift_join,← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (pow_nonneg (sub_pos.mpr hz.2).le _),
      weight_step u hz hx,ENNReal.ofReal_mul]
    exact div_nonneg (mul_nonneg (rpow_nonneg hz.1.le _) (rpow_nonneg (sub_nonneg.mpr hz.2.le) _))
      (beta_pos (first_pos u) (last_pos u)).le

def law (u : Shape (n+1)) := (volume.restrict (region n)).withDensity
  (fun x => ENNReal.ofReal (weight u x))

theorem density (u : Shape (n+1)) : (distLaw u).map drop = law u := by
  ext s hs
  rw [Measure.map_apply drop_cont.measurable hs,law,withDensity_apply _ hs,
    ← lintegral_indicator_one (drop_cont.measurable hs),
    integral_density u (F := (drop ⁻¹' s).indicator 1) (measurable_const.indicator (drop_cont.measurable hs)),
    ← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases h : x ∈ s <;> simp [indicator,h]


instance probability (u : Shape (n+1)) : IsProbabilityMeasure (law u) := by
  rw [← density]
  exact (Measure.isProbabilityMeasure_map_iff drop_cont.measurable.aemeasurable).mpr inferInstance

theorem interior (u : Shape (n+1)) : ∀ᵐ x ∂law u, x ∈ region n :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (region_meas _))

theorem lift_law (u : Shape (n+1)) : (law u).map lift = distLaw u := by
  rw [← density,Measure.map_map lift_cont.measurable drop_cont.measurable]
  refine Eq.trans (Measure.map_congr ?_) Measure.map_id
  filter_upwards [SimplexJacobi.support u] with y hy
  exact lift_drop hy.2

end FlagAreas.Reduced
