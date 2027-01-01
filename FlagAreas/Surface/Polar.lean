module

public import FlagAreas.Surface.Coordinates

/-! The squared moduli and relative phases under normalized spherical volume. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Surface

variable {n : ℕ} {u : Coord n} {μ : Measure (Coord n)}

open UnitAddTorus Period Loop
open scoped Pointwise

open Pinned

variable {z : Row n}

variable [IsFiniteMeasure μ]

theorem inside_ae (hn : 0 < n) (ref : Reference μ) : ∀ᵐ x ∂sigma n, inside (squared x) := by
  have H := ref.law_inside 0
  rwa [← uniform hn ref,ae_map_iff squared_cont.measurable.aemeasurable inside_meas] at H

def randomize (z : Row n) (w : Sphere n × Torus n) : Point n :=
  (squared w.1,w.2 + (coord z w.1).2)

theorem randomize_meas (z : Row n) : Measurable (randomize z) :=
  (squared_cont.measurable.comp measurable_fst).prodMk
    (measurable_snd.add ((coord_meas z).snd.comp measurable_fst))

theorem average (hn : 0 < n) (ref : Reference μ) (z : Row n) :
    ((sigma n).prod volume).map (randomize z) = base μ := by
  ext A hA
  rw [Measure.map_apply (randomize_meas z) hA,Measure.prod_apply ((randomize_meas z) hA),
    base,Measure.prod_apply hA,← uniform hn ref,
    lintegral_map (measurable_measure_prodMk_left hA) squared_cont.measurable]
  refine lintegral_congr_ae (.of_forall fun x => ?_)
  exact (measurePreserving_add_right volume (coord z x).2).measure_preimage
    (show MeasurableSet (Prod.mk (squared x) ⁻¹' A) from measurable_prodMk_left hA).nullMeasurableSet

theorem coordinates (hn : 0 < n) (ref : Reference μ) (hz : ∀ i, z i ≠ 0) :
    (sigma n).map (coord z) = base μ := by
  have := probability hn
  rw [← average hn ref z]
  ext A hA
  rw [Measure.map_apply (randomize_meas z) hA,Measure.prod_apply_symm ((randomize_meas z) hA)]
  have he (v : Torus n) : sigma n ((fun x => (x,v)) ⁻¹' (randomize z ⁻¹' A)) =
      (sigma n).map (coord z) A := by
    rw [Measure.map_apply (coord_meas z) hA,← (invariant (rotation v)).measure_preimage
      ((coord_meas z) hA).nullMeasurableSet]
    apply measure_congr
    filter_upwards [inside_ae hn ref] with x hx
    simp only [mem_preimage,coord_act hz v x hx,randomize]
  simp_rw [he]
  simp

/-- Spherical probability represented on complex rows. -/
def normalized (n : ℕ) := (sigma n).map (fun x => row x.val)

theorem row_meas : Measurable (fun x : Sphere n => row x.val) :=
  row_cont.measurable.comp measurable_subtypeVal

theorem normalized_polar (hn : 0 < n) (ref : Reference μ) (hz : ∀ i, z i ≠ 0) :
    (normalized n).map (polar z) = base μ := by
  rw [normalized,Measure.map_map (polar_meas z) row_meas]
  exact coordinates hn ref hz

theorem normalized_vector (hn : 0 < n) (ref : Reference μ) (hz : ∀ i, z i ≠ 0) :
    (base μ).map (vector z) = normalized n := by
  rw [← normalized_polar hn ref hz,Measure.map_map (vector_cont z).measurable (polar_meas z),
    show vector z ∘ polar z = id from funext (vector_polar hz),Measure.map_id]

end FlagAreas.Surface
