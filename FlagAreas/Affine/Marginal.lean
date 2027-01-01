module

public import FlagAreas.Affine.Compare

/-! Reconstruction of the affine observations from invariant tests. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Construction
open scoped NNReal Matrix.Norms.Operator BigOperators ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Affine

open FlagAreas.Uniqueness

variable {n : ℕ} {r : Fin n} {F : Mat n → ℂ}
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t : ℝ} {A : Set Ω}
variable {Ω' : Type*} [m' : MeasurableSpace Ω'] {Q : Measure Ω'}
    {ℱ' : Filtration ℝ≥0 m'} {V : ℝ → Ω' → Frame n} {B : Set Ω'}
    {Y : ℝ → Ω' → FullFlag n}

def decode (r : Fin n) (z : AffineSpace n) : AffineSpace n :=
  fun p => z p / z (r,p.2)

theorem decode_meas (r : Fin n) : Measurable (decode r) :=
  Measurable.of_eval fun p => (measurable_pi_apply p).div (measurable_pi_apply _)

theorem decode_probe (r : Fin n) (R : Frame n) (h : InChart R r) :
    decode r (probe r R) = ratios r R := by
  funext p
  exact mul_div_mul_right _ _ ((map_ne_zero (starRingEnd ℂ)).mpr (h p.2))

theorem recover (p : FlagDiffusion P ℱ r X) (hs : 0 ≤ s) :
    (P.restrict A).map (coordinates X r s) =
      ((P.restrict A).map (observe r (lift r X) s)).map (decode r) := by
  rw [Measure.map_map (decode_meas r) (observe_meas r (lift_cont p) hs)]
  apply Measure.map_congr
  filter_upwards [ae_restrict_of_ae (lift_spec p)] with x hx
  rw [Function.comp_apply,observe,decode_probe _ _ (hx s hs).1,← projected_coordinates]
  exact congrArg (coord r) (hx s hs).2.1.symm

theorem coord_meas (p : FlagDiffusion P ℱ r X) (hs : 0 ≤ s) : Measurable (coordinates X r s) :=
  (p.adapted ⟨s,hs⟩).mono (ℱ.le _) le_rfl

theorem same_of_map (p : FlagDiffusion P ℱ r X) (q : FlagDiffusion Q ℱ' r Y)
    (hs : 0 ≤ s)
    (h : (P.restrict A).map (coordinates X r s) = (Q.restrict B).map (coordinates Y r s)) :
    Same P (lift r X) A Q (lift r Y) B s := by
  intro F hF _
  have H := congrArg (fun μ => ∫ z, F (restore r z) ∂μ) h
  have hc : Continuous (fun z => F (restore r z)) := (hF.comp (restore_smooth r)).continuous
  rw [integral_map (coord_meas p hs).aemeasurable hc.aestronglyMeasurable,
    integral_map (coord_meas q hs).aemeasurable hc.aestronglyMeasurable] at H
  refine Eq.trans (integral_congr_ae ?_) (H.trans (integral_congr_ae ?_))
  · filter_upwards [ae_restrict_of_ae (lift_spec p)] with x hx
    exact congrArg F (hx s hs).2.2
  filter_upwards [ae_restrict_of_ae (lift_spec q)] with x hx
  exact congrArg F (hx s hs).2.2.symm

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem propagate (p : FlagDiffusion P ℱ r X) (q : FlagDiffusion Q ℱ' r Y)
    (hs : 0 ≤ s) (ht : s ≤ t)
    (hA : MeasurableSet[ℱ s.toNNReal] A) (hB : MeasurableSet[ℱ' s.toNNReal] B)
    (h : (P.restrict A).map (coordinates X r s) = (Q.restrict B).map (coordinates Y r s)) :
    (P.restrict A).map (coordinates X r t) = (Q.restrict B).map (coordinates Y r t) := by
  have : NeZero n := ⟨by have := r.isLt; omega⟩
  have H := (same_of_map p q hs h).propagate (lift_cont p) (problem p)
    (lift_cont q) (problem q) hs ht hA hB
  rw [recover p (hs.trans ht),recover q (hs.trans ht),
    H.observe_map r (lift_cont p) (lift_cont q) (hs.trans ht)]

end FlagAreas.Affine
