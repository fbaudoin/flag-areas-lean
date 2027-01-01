module

public import FlagAreas.Period.Lift

/-! Exchanging lattice sums with integrals, including nonnegative periodizations. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Period

variable {n : ℕ} {x y z : Coord n} {b t s : ℝ}

variable {Ω ι : Type*} [Countable ι] [MeasurableSpace Ω] {μ : Measure Ω}

theorem integrate_nonneg {F : ι → Ω → ℝ} {g : Ω → ℝ} (hi : Integrable g μ)
    (hm : ∀ i, AEStronglyMeasurable (F i) μ)
    (hp : ∀ᵐ w ∂μ, ∀ i, 0 ≤ F i w)
    (h : ∀ᵐ w ∂μ, HasSum (fun i => F i w) (g w)) :
    HasSum (fun i => ∫ w, F i w ∂μ) (∫ w, g w ∂μ) := by
  have H (s : Finset ι) : Integrable (fun w => ∑ i ∈ s, F i w) μ := by
    refine hi.mono' (Finset.aestronglyMeasurable_fun_sum _ fun i _ => hm i) ?_
    filter_upwards [hp,h] with w hw he
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => hw i),← he.tsum_eq]
    exact he.summable.sum_le_tsum s fun i _ => hw i
  have hF (i : ι) : Integrable (F i) μ := by simpa using H {i}
  have K : Tendsto (fun s : Finset ι => ∫ w, ∑ i ∈ s, F i w ∂μ) atTop (𝓝 (∫ w, g w ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence g
      (.of_forall fun s => (H s).1) ?_ hi h
    filter_upwards with s
    filter_upwards [hp,h] with w hw he
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => hw i),← he.tsum_eq]
    exact he.summable.sum_le_tsum s fun i _ => hw i
  simp_rw [integral_finsetSum _ (fun i _ => hF i)] at K
  exact K

theorem integrate_fourier {F : ι → Ω → ℂ} {g : Ω → ℝ} {c : ι → ℝ}
    (hi : Integrable g μ) (hc : Summable c) (hm : ∀ i, AEStronglyMeasurable (F i) μ)
    (hb : ∀ᵐ w ∂μ, ∀ i, ‖F i w‖ ≤ c i * g w) :
    (∫ w, ∑' i, F i w ∂μ) = ∑' i, ∫ w, F i w ∂μ := by
  have h (i : ι) : Integrable (F i) μ :=
    (hi.const_mul _).mono' (hm i) (hb.mono fun _ hw => hw i)
  apply Eq.symm
  apply integral_tsum_of_summable_integral_norm h
  refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _)
    (fun i => ?_) (hc.mul_right (∫ w, g w ∂μ))
  rw [← integral_const_mul]
  exact integral_mono_ae (h i).norm (hi.const_mul _) (hb.mono fun _ hw => hw i)

theorem signed_shift (v : Coord n) : MeasurePreserving (fun w => v-w) volume volume :=
  (measurePreserving_add_left volume v).comp (Measure.measurePreserving_neg volume)

theorem wrapped_sum (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hx : inside x) (hy : inside y)
    (v : Coord n) :
    ∀ᵐ w : Coord n, HasSum (fun k : WindingIndex n => turns b t x y (v+grid k-w))
      (wrapped b t x y (wrap (v-w))).re := by
  filter_upwards [(signed_shift v).quasiMeasurePreserving.ae (lattice_ae hn hb ht hx hy)] with w hw
  exact hw.congr_fun (fun k => by rw [sub_add_eq_add_sub])

end FlagAreas.Period
