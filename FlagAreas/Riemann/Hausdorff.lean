module

public import FlagAreas.Riemann.Lower
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-! Local finiteness and full support of top-dimensional Hausdorff measure. -/

open Filter Topology Set Bundle Manifold Metric MeasureTheory
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace FlagAreas.Riemann

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M]

local notation "I" => 𝓘(ℝ, E)


variable [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]

open Module

theorem finite_near (x : M) :
    (μH[(finrank ℝ E : ℝ)] : Measure M).FiniteAtFilter (𝓝 x) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨r,hr,C,hC⟩ := inverse_lipschitz (E := E) x
  let s := ball (extChartAt I x x) r
  have H := hC.hausdorffMeasure_image_le (d := (finrank ℝ E : ℝ)) (by positivity)
  have he : (extChartAt I x).symm '' s ∈ 𝓝 x := by
    refine mem_of_superset (inter_mem (extChartAt_source_mem_nhds («I» := I) x)
      ((continuousAt_extChartAt («I» := I) x).preimage_mem_nhds (ball_mem_nhds _ hr))) ?_
    exact fun y hy => ⟨_,hy.2,(extChartAt I x).left_inv hy.1⟩
  refine ⟨_,he,H.trans_lt ?_⟩
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
    measure_ball_lt_top

theorem positive_near (x : M) {s : Set M} (hs : s ∈ 𝓝 x) :
    0 < μH[(finrank ℝ E : ℝ)] s := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨t,ht,C,hC⟩ := chart_lipschitz (E := E) x
  have H := (hC.mono (inter_subset_left (s := t) (t := s))).hausdorffMeasure_image_le
    (d := (finrank ℝ E : ℝ)) (by positivity)
  have he : extChartAt I x '' (t ∩ s) ∈ 𝓝 (extChartAt I x x) := by
    rw [← map_extChartAt_nhds_of_boundaryless]
    exact image_mem_map (inter_mem ht hs)
  have hp := Measure.measure_pos_of_mem_nhds (μ := μH[(finrank ℝ E : ℝ)]) he
  by_contra! hz
  have h0 : μH[(finrank ℝ E : ℝ)] (t ∩ s) = 0 := le_bot_iff.mp ((measure_mono (inter_subset_right (s := t) (t := s))).trans hz)
  rw [h0,mul_zero] at H
  exact hp.not_ge H

end FlagAreas.Riemann
