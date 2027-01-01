module

public import FlagAreas.Doob.Unique
public import FlagAreas.Positive.Main

/-! Equivalence of the bridge and ordinary histories before pinning. -/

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

theorem density_pos (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hz : z ∈ regularSphere n) (hy : y ∈ regularSphere n) :
    0 < density b t z y :=
  ENNReal.ofReal_pos.mpr (Positive.heat_pos hn hb ht hz hy _)

omit [IsProbabilityMeasure R] in
theorem weighted_null (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) (hst : s < t) (A : Set (Pinned.Path n)) :
    weighted b t s z R A = 0 ↔ R A = 0 := by
  let f (γ : Pinned.Path n) := density b (t-s) (position s γ) z
  have hm : Measurable f := (right_meas (by omega) _ _ _).comp (pos_meas s)
  have he : {γ | f γ ≠ 0} ∩ A =ᵐ[R] A := by
    filter_upwards [regular_ae p s] with γ h
    exact and_iff_right (density_pos hn hb (sub_pos.mpr hst) h hz).ne'
  rw [weighted,smul_apply,smul_eq_mul,mul_eq_zero,ENNReal.inv_eq_zero,
    or_iff_right (show density b t z z ≠ ∞ from ENNReal.ofReal_ne_top),withDensity_apply_eq_zero hm,measure_congr he]

theorem equivalent [IsFiniteMeasure μ] (ref : Reference μ)
    (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) (hs : 0 ≤ s) (hst : s < t)
    {E : Set (ℝ≥0 → Row n)} (hE : MeasurableSet E) :
    bridge μ b t z R (observed (t/2) s ⁻¹' E) = 0 ↔ R (history s ⁻¹' E) = 0 := by
  rw [← Measure.map_apply (observed_meas (t/2) s) hE,bridge_law ref hn hb p hz hs hst,
    Measure.map_apply (history_meas s) hE,weighted_null hn hb p hz hst]

theorem transition_null (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hz : z ∈ regularSphere n) (E : Set (Row n)) :
    transition b t z E = 0 ↔ normalized n E = 0 := by
  have hn' : 0 < n := by omega
  have he : {y | density b t z y ≠ 0} ∩ E =ᵐ[normalized n] E := by
    filter_upwards [regular_volume hn'] with y h
    exact and_iff_right (density_pos hn hb ht hz h).ne'
  rw [transition,ite_eq_left ⟨ht,hz⟩,withDensity_apply_eq_zero (left_meas hn' b t z),
    measure_congr he]


def pinnedStep (b t u : ℝ) (z w : Row n) :=
  (density b (t+u) w z)⁻¹ • (transition b t w).withDensity (fun y => density b u y z)

theorem pinned_prob (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    {u : ℝ} (hu : 0 < u) (hz : z ∈ regularSphere n) (hw : w ∈ regularSphere n) :
    IsProbabilityMeasure (pinnedStep b t u z w) := by
  constructor
  rw [pinnedStep,smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,convolution hn hb ht hu hw hz]
  exact ENNReal.inv_mul_cancel (density_pos hn hb (add_pos ht hu) hw hz).ne' ENNReal.ofReal_ne_top

theorem pinned_apply (hn : 0 < n) (b t u : ℝ) (z : Row n) {E : Set (Row n)}
    (hE : MeasurableSet E) : Measurable (fun w => pinnedStep b t u z w E) := by
  simp only [pinnedStep,smul_apply,smul_eq_mul,withDensity_apply _ hE,← lintegral_indicator hE]
  exact (right_meas hn b (t+u) z).inv.mul
    ((Measure.measurable_lintegral ((right_meas hn b u z).indicator hE)).comp (transition_meas hn b t))

end FlagAreas.Doob
