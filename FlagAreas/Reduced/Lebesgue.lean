module

public import FlagAreas.Reduced.Weight

/-! Lebesgue measure under splitting off the first coordinate and radial rescaling. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral FlagAreas.SimplexJacobi

@[expose] public noncomputable section

namespace FlagAreas.Reduced

open FlagAreas.Koornwinder (rest)
variable {n : ℕ} {u : Shape (n+1)} {x : Coord n}


theorem join_volume : MeasurePreserving (fun p : ℝ × Coord n => join p.1 p.2) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have he : (fun p : ℝ × Coord n => join p.1 p.2) = e.symm := by
    funext p
    apply e.injective
    rw [e.apply_symm_apply]
    apply Prod.ext
    · rfl
    funext i
    change join p.1 p.2 (Fin.succAbove 0 i) = _
    rw [Fin.zero_succAbove]
    simp [join]
  rw [he]
  exact (volume_preserving_piFinSuccAbove _ _).symm e

theorem join_integral {F : Coord (n+1) → ENNReal} (hF : Measurable F) :
    ∫⁻ y, F y = ∫⁻ z : ℝ, ∫⁻ x : Coord n, F (join z x) := by
  have H := join_volume (n := n)
  rw [← H.map_eq,lintegral_map hF H.measurable]
  exact lintegral_prod _ (hF.comp H.measurable).aemeasurable

theorem scale_integral {F : Coord n → ENNReal} (hF : Measurable F) {c : ℝ} (hc : 0 < c) :
    ∫⁻ y, F y = ∫⁻ x, ENNReal.ofReal (c^n) * F (c • x) := by
  rw [lintegral_const_mul _ (by fun_prop),← lintegral_map hF (g := fun a : Coord n => c • a) (by fun_prop),
    Measure.map_addHaar_smul _ hc.ne',lintegral_smul_measure,smul_eq_mul,← mul_assoc]
  simp only [Coord,Module.finrank_pi,Fintype.card_fin,abs_of_pos (inv_pos.mpr (pow_pos hc _))]
  rw [← ENNReal.ofReal_mul (pow_pos hc n).le,mul_inv_cancel₀ (pow_pos hc n).ne',
    ENNReal.ofReal_one,one_mul]

theorem join_first {z : ℝ} (hx : join z x ∈ region (n+1)) : z ∈ Ioo (0:ℝ) 1 := by
  have H := hx.2
  rw [Fin.sum_univ_succ] at H
  simp only [join,Fin.cons_zero,Fin.cons_succ] at H
  have hp : ∀ i, 0 < x i := fun i => by simpa [join] using hx.1 i.succ
  exact ⟨hx.1 0,by linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hp i).le)]⟩

theorem join_region {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (x : Coord n) :
    join z ((1-z) • x) ∈ region (n+1) ↔ x ∈ region n := by
  rw [mem_region,lift_join,mem_region]
  refine ⟨fun h => ⟨?_,lift_sum x⟩,fun h => split_inside hz h⟩
  intro i
  have e : 0 < (1-z) * lift x i := by simpa [splitPoint] using h.1 i.succ
  exact pos_of_mul_pos_right e (sub_pos.mpr hz.2).le


theorem region_integral {F : Coord (n+1) → ENNReal} (hF : Measurable F) :
    ∫⁻ y in region (n+1), F y =
      ∫⁻ z in Ioo (0:ℝ) 1, ∫⁻ x in region n, ENNReal.ofReal ((1-z)^n) * F (join z ((1-z) • x)) := by
  rw [← lintegral_indicator (region_meas _),join_integral (hF.indicator (region_meas _)),
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem hz,← lintegral_indicator (region_meas n)]
    have hm : Measurable (fun x : Coord n => join z x) :=
      (join_cont.measurable.comp (measurable_const.prodMk measurable_id))
    refine (scale_integral ((hF.indicator (region_meas _)).comp hm) (sub_pos.mpr hz.2)).trans ?_
    refine lintegral_congr fun x => ?_
    simp only [Function.comp_apply]
    by_cases h : x ∈ region n
    · rw [indicator_of_mem ((join_region hz x).mpr h),indicator_of_mem h]
    rw [indicator_of_notMem (mt (join_region hz x).mp h),indicator_of_notMem h,mul_zero]
  rw [indicator_of_notMem hz]
  have hn (x : Coord n) : join z x ∉ region (n+1) := fun h => hz (join_first h)
  simp [hn]

end FlagAreas.Reduced
