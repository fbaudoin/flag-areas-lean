module

public import FlagAreas.Doob.Equivalent

/-! The time-dependent transition kernel of a pinned loop. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Doob

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

open Bridge
open Surface (vector polar phase)
variable {w y : Row n} {μ : Measure (Coord n)}

variable [IsProbabilityMeasure R] {A B : Set (Pinned.Path n)}

variable {r : ℝ} {E : Set (Row n)}

theorem weighted_step (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) (hs : 0 ≤ s) (hsr : s < r) (hrt : r < t)
    (ha : Past s A) (hE : MeasurableSet E) :
    weighted b t r z R (position r ⁻¹' E ∩ A) =
      ∫⁻ γ in A, pinnedStep b (r-s) (t-r) z (position s γ) E ∂weighted b t s z R := by
  have hn' : 0 < n := by omega
  have hm := right_meas hn' b (t-r) z
  have hk := (pinned_apply hn' b (r-s) (t-r) z hE).comp (pos_meas s)
  have he := advance_event hn hb p hs hsr ha (hm.indicator hE)
  have h : (fun γ => E.indicator (fun w => density b (t-r) w z) (position r γ)) =
      (position r ⁻¹' E).indicator (fun γ => density b (t-r) (position r γ) z) := by
    funext γ
    by_cases hw : position r γ ∈ E <;> simp [hw]
  rw [h,lintegral_indicator (pos_meas r hE),Measure.restrict_restrict (pos_meas r hE)] at he
  unfold weighted
  rw [smul_apply,smul_eq_mul,withDensity_apply _ ((pos_meas r hE).inter ha.meas),he,
    Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul]
  erw [setLIntegral_withDensity_eq_setLIntegral_mul _
    ((right_meas hn' b (t-s) z).comp (pos_meas s)) hk ha.meas]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (regular_ae p s)] with γ hw
  have hp := density_pos hn hb (sub_pos.mpr (hsr.trans hrt)) hw hz
  simp only [Function.comp_apply,Pi.mul_apply,pinnedStep,smul_apply,smul_eq_mul,
    show r-s+(t-r) = t-s by ring,withDensity_apply _ hE]
  rw [← mul_assoc,ENNReal.mul_inv_cancel hp.ne' ENNReal.ofReal_ne_top,one_mul,
    ← lintegral_indicator hE,transition,ite_eq_left ⟨sub_pos.mpr hsr,hw⟩,
    lintegral_withDensity_eq_lintegral_mul _ (left_meas hn' b _ _) (hm.indicator hE)]
  rfl


def previous (s : ℝ) (x : ℝ≥0 → Row n) (i : ℝ≥0) := x (min s.toNNReal i)

theorem previous_meas (s : ℝ) : Measurable (previous (n := n) s) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem conditional [IsFiniteMeasure μ] (ref : Reference μ)
    (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) (hs : 0 ≤ s) (hsr : s < r) (hrt : r < t)
    {D : Set (ℝ≥0 → Row n)} (hD : MeasurableSet D) (hE : MeasurableSet E) :
    bridge μ b t z R (loop (t/2) r ⁻¹' E ∩ observed (t/2) s ⁻¹' D) =
      ∫⁻ w in observed (t/2) s ⁻¹' D,
        pinnedStep b (r-s) (t-r) z (loop (t/2) s w) E ∂bridge μ b t z R := by
  have hr := hs.trans hsr.le
  let G := (fun x : ℝ≥0 → Row n => x r.toNNReal) ⁻¹' E ∩ previous s ⁻¹' D
  have hG : MeasurableSet G := ((measurable_pi_apply r.toNNReal) hE).inter (previous_meas s hD)
  have he : observed (t/2) r ⁻¹' G = loop (n := n) (t/2) r ⁻¹' E ∩ observed (t/2) s ⁻¹' D := by
    ext w
    have H : previous s (observed (t/2) r w) = observed (t/2) s w := by
      funext i
      simp only [previous,observed,NNReal.coe_min,Real.coe_toNNReal _ hs,
        ← min_assoc,min_eq_right hsr.le]
    simp only [G,mem_preimage,mem_inter_iff,H,observed,Real.coe_toNNReal _ hr,min_self]
  have hg : history r ⁻¹' G = position r ⁻¹' E ∩ history s ⁻¹' D := by
    ext γ
    have H : previous s (history r γ) = history s γ := by
      funext i
      simp only [previous,history,NNReal.coe_min,Real.coe_toNNReal _ hs,
        ← min_assoc,min_eq_right hsr.le]
    simp only [G,mem_preimage,mem_inter_iff,H,history,Real.coe_toNNReal _ hr,min_self]
  rw [← he,← Measure.map_apply (observed_meas _ _) hG,bridge_law ref hn hb p hz hr hrt,
    Measure.map_apply (history_meas r) hG,hg,
    weighted_step hn hb p hz hs hsr hrt ⟨D,hD,rfl⟩ hE]
  let K (x : ℝ≥0 → Row n) := pinnedStep b (r-s) (t-r) z (x s.toNNReal) E
  have hm : Measurable K :=
    (pinned_apply (by omega) b (r-s) (t-r) z hE).comp (measurable_pi_apply s.toNNReal)
  have H := congrArg (fun ν => ∫⁻ x in D, K x ∂ν)
    (bridge_law ref hn hb p hz hs (hsr.trans hrt))
  change (∫⁻ x in D, K x ∂(bridge μ b t z R).map (observed (t/2) s)) = _ at H
  rw [Measure.restrict_map (observed_meas _ _) hD,lintegral_map hm (observed_meas _ _),
    Measure.restrict_map (history_meas _) hD,lintegral_map hm (history_meas _)] at H
  simpa only [K,observed,history,Real.coe_toNNReal _ hs,min_self] using H.symm

end FlagAreas.Doob
