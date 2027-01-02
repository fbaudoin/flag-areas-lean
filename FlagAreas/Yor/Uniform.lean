module

public import FlagAreas.Yor.Manuscript
public import FlagAreas.Reduced.Density
public import FlagAreas.JacobiProcess.Specialize

/-! Lebesgue and spherical descriptions of the uniform law on the simplex. -/

open MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint FlagAreas.JacobiProcess
open scoped ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Yor

open Surface (normalized)
variable {n : ℕ}

/-- The first n coordinates carry n! times Lebesgue measure on the open
simplex. The last coordinate is one minus their sum. -/
def uniform (n : ℕ) : Measure (Coord (n+1)) :=
  ((n.factorial : ℝ≥0∞) • (volume.restrict (Reduced.region n))).map Reduced.lift

theorem uniform_weight (x : Coord n) : Reduced.weight (shapes 0) x = n.factorial := by
  rw [Reduced.weight_eq]
  simp [SimplexJacobi.sum,shapes,Real.Gamma_nat_eq_factorial]

theorem uniform_eq {μ : Measure (Coord (n+1))} (h : Reference μ) :
    uniform n = law 0 μ := by
  rw [← law_shapes 0 h,← Reduced.lift_law,Reduced.law]
  simp_rw [uniform_weight]
  rw [withDensity_const]
  simp [uniform]

instance uniform_probability (n : ℕ) : IsProbabilityMeasure (uniform n) := by
  obtain ⟨μ,_,h⟩ := reference_exists (Nat.succ_pos n)
  rw [uniform_eq h]
  exact h.probability 0 (Nat.succ_pos n)

theorem uniform_masses (n : ℕ) : (normalized (n+1)).map masses = uniform n := by
  obtain ⟨μ,_,h⟩ := reference_exists (Nat.succ_pos n)
  rw [uniform_eq h,Surface.normalized,Measure.map_map (by unfold masses; fun_prop) Surface.row_meas]
  exact Surface.uniform (Nat.succ_pos n) h

theorem inside_masses (n : ℕ) : ∀ᵐ w ∂normalized (n+1), inside (masses w) := by
  obtain ⟨μ,_,h⟩ := reference_exists (Nat.succ_pos n)
  exact (ae_map_iff Surface.row_meas.aemeasurable
    (show MeasurableSet {w : Row (n+1) | inside (masses w)} from
      (show Measurable (masses (n := n+1)) by unfold masses; fun_prop) inside_meas)).mpr
    (Surface.inside_ae (Nat.succ_pos n) h)

end FlagAreas.Yor
