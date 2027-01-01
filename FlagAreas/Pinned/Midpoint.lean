module

public import FlagAreas.Pinned.Composition

/-! The squared transition density, normalized to a midpoint probability. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Pinned

open FlagAreas.Period ProbabilityTheory

variable {n : ℕ} {x y v : Coord n} {b t ε : ℝ}

variable {μ : Measure (Coord n)}

def mid (μ : Measure (Coord n)) (b t : ℝ) (x : Coord n) :=
  (base μ).withDensity (fun p => heat b t x p ^ 2)

def mass (b t : ℝ) (x : Coord n) :=
  ENNReal.ofReal (Period.kernel b (t+t) x x 0)

theorem sum_difference (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (p : Point n) (hp : inside p.1) :
    ∑' k, difference b t x k p = heat b t x p ^ 2 := by
  have H := sheet_sum hn hb ht hx p hp
  have he (j : WindingIndex n) :
      ∑' k, sheet b t x (j-k) p = heat b t x p :=
    ((Equiv.subLeft j).tsum_eq (fun k => sheet b t x k p)).trans H
  unfold difference
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left,he,ENNReal.tsum_mul_right,H,sq]

theorem mid_mass [IsFiniteMeasure μ] (ref : Reference μ) (hn : 2 ≤ n)
    (hb : b ≠ 0) (ht : 0 < t) (hx : inside x) :
    mid μ b t x univ = mass b t x := by
  rw [mid,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have he : (fun p => heat b t x p ^ 2) =ᵐ[base μ] fun p => ∑' k, difference b t x k p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ref.law_inside 0)] with p hp
    exact (sum_difference hn hb ht hx p hp).symm
  rw [lintegral_congr_ae he,lintegral_tsum
    (fun k => (difference_meas (show 0 < n by omega) b t x k).aemeasurable)]
  simp_rw [difference_mass ref hn hb ht hx]
  have H := pointwise hn hb (add_pos ht ht) hx hx 0
  simp only [zero_add] at H
  exact (ENNReal.ofReal_tsum_of_nonneg (f := fun k : WindingIndex n =>
    turns b (t+t) x x (grid k)) (fun _ => turns_nonneg hn hb (add_pos ht ht) hx hx _)
    H.summable).symm.trans (congrArg ENNReal.ofReal H.tsum_eq)

theorem mass_pos (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hx : inside x) :
    0 < mass b t x :=
  ENNReal.ofReal_pos.mpr (kernel_pos hn hb (add_pos ht ht) hx hx)

def midpoint (μ : Measure (Coord n)) (b t : ℝ) (x : Coord n) :=
  (mass b t x)⁻¹ • mid μ b t x

theorem midpoint_prob [IsFiniteMeasure μ] (ref : Reference μ) (hn : 2 ≤ n)
    (hb : b ≠ 0) (ht : 0 < t) (hx : inside x) :
    IsProbabilityMeasure (midpoint μ b t x) := by
  constructor
  rw [midpoint,smul_apply,smul_eq_mul,mid_mass ref hn hb ht hx,
    ENNReal.inv_mul_cancel (mass_pos hn hb ht hx).ne' ENNReal.ofReal_ne_top]

theorem midpoint_ac (hn : 0 < n) :
    midpoint μ b t x ≪ (base μ).withDensity (heat b t x) := by
  have he : mid μ b t x = ((base μ).withDensity (heat b t x)).withDensity (heat b t x) := by
    rw [← withDensity_mul _ (heat_meas hn b t x) (heat_meas hn b t x)]
    simp [mid,sq,Pi.mul_def]
  intro s hs
  rw [midpoint,smul_apply,he,withDensity_absolutelyContinuous _ _ hs,smul_zero]

end FlagAreas.Pinned
