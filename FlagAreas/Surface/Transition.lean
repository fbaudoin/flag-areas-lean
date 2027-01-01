module

public import FlagAreas.Surface.Polar

/-! The Berger transition and winding-sector densities against normalized spherical volume. -/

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

variable {R : Measure (Path n)} {b t : ℝ}

theorem transport [IsFiniteMeasure μ] (hn : 0 < n) (ref : Reference μ)
    (hz : ∀ i, z i ≠ 0) {f : Point n → ENNReal} (hf : Measurable f) :
    ((base μ).withDensity f).map (vector z) =
      (normalized n).withDensity (fun w => f (polar z w)) := by
  ext A hA
  have hm := (vector_cont z).measurable
  rw [Measure.map_apply hm hA,withDensity_apply _ (hm hA),withDensity_apply _ hA,
    ← normalized_polar hn ref hz,Measure.restrict_map (polar_meas z) (hm hA),
    lintegral_map hf (polar_meas z)]
  rw [← preimage_comp,show vector z ∘ polar z = id from funext (vector_polar hz),preimage_id]

def position (t : ℝ) (γ : Path n) := (γ t).1

theorem position_eq (hz : ∀ i, z i ≠ 0) (t : ℝ) {γ : Path n} (hg : Good z γ) :
    position t γ = vector z (project (endpoint t γ)) := by
  rw [position,← recover hz hg t,← vector_wrap,wrap_repr]

theorem law_transfer [IsFiniteMeasure μ] (hn : 0 < n) (ref : Reference μ)
    (hz : ∀ i, z i ≠ 0) (hg : ∀ᵐ γ ∂R, Good z γ) {f : Point n → ENNReal} (hf : Measurable f)
    (hl : R.map (project ∘ endpoint t) = (base μ).withDensity f) :
    R.map (position t) = (normalized n).withDensity (fun w => f (polar z w)) := by
  rw [← transport hn ref hz hf,← hl,Measure.map_map (vector_cont z).measurable
    ((project_meas n).comp (endpoint_meas t))]
  exact Measure.map_congr (hg.mono fun _ h => position_eq hz t h)

theorem transition [IsProbabilityMeasure R] (hn : 2 ≤ n) (hb : b ≠ 0)
    (ht : 0 < t) (hx : OnSphere z) (hz : ∀ i, z i ≠ 0) (p : Source b z R) :
    R.map (position t) =
      (normalized n).withDensity (fun w => heat b t (masses z) (polar z w)) := by
  have hn' : 0 < n := by omega
  obtain ⟨μ,hμ,ref⟩ := reference_exists hn'
  have hi : inside (masses z) := ⟨fun i => pow_pos (norm_pos_iff.mpr (hz i)) _,hx⟩
  exact law_transfer hn' ref hz p.good (heat_meas hn' b t _)
    (project_law ref hn hb ht hi (endpoint_meas t) (p.lifted ref t ht))

theorem sector_density (hn : 0 < n) (ht : 0 < t) (hz : ∀ i, z i ≠ 0)
    (p : Source b z R) (k : WindingIndex n) :
    (R.restrict (sector (endpoint t) k)).map (position t) =
      (normalized n).withDensity (fun w => sheet b t (masses z) k (polar z w)) := by
  obtain ⟨μ,hμ,ref⟩ := reference_exists hn
  exact law_transfer hn ref hz (ae_restrict_of_ae p.good) (sheet_meas hn b t _ k)
    (sheet_law ref hn (endpoint_meas t) (p.lifted ref t ht) k)

end FlagAreas.Surface
