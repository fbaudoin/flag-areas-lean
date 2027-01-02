module

public import FlagAreas.JacobiProcess.Specialize
public import FlagAreas.SimplexJacobi.Semigroup

/-! Jacobi transition probabilities including singular starting points. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.JacobiProcess

open FlagAreas.Koornwinder (rest)
open SimplexJacobi (Shape)
variable {n : ℕ} {u : Shape (n+1)} {x y : Coord (n+1)} {t s : ℝ}


open SimplexJacobi (distLaw)

def density (u : Shape (n+1)) (t : ℝ) (x y : Coord (n+1)) :=
  ENNReal.ofReal (SimplexJacobi.transition u x y t)

theorem density_meas (u : Shape (n+1)) (t : ℝ) :
    Measurable (Function.uncurry (density u t)) := by
  apply Measurable.ennreal_ofReal
  refine Measurable.tsum (f := fun i (z : Coord (n+1) × Coord (n+1)) =>
    SimplexJacobi.term u z.1 z.2 i t) fun i => ?_
  unfold SimplexJacobi.term SimplexJacobi.block SimplexJacobi.normalized
  fun_prop

open Classical in
def transition (u : Shape (n+1)) (t : ℝ) (x : Coord (n+1)) : Measure (Coord (n+1)) :=
  if 0 < t ∧ Simplex x then (distLaw u).withDensity (density u t x)
  else Measure.dirac x

theorem transition_meas (u : Shape (n+1)) (t : ℝ) : Measurable (transition u t) := by
  classical
  refine Measurable.ite (show MeasurableSet {z : Coord (n+1) | 0 < t ∧ Simplex z} by
    by_cases ht : 0 < t; · simp only [ht,true_and];exact simplex_meas
    simp [ht]) ?_ Measure.measurable_dirac
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  simp only [withDensity_apply _ hE]
  exact (density_meas u t).lintegral_prod_right'

@[simp] theorem transition_zero (u : Shape (n+1)) (x : Coord (n+1)) :
    transition u 0 x = Measure.dirac x := by simp [transition]

instance probability (u : Shape (n+1)) (t : ℝ) (x : Coord (n+1)) :
    IsProbabilityMeasure (transition u t x) := by
  by_cases h : 0 < t ∧ Simplex x
  · rw [transition,ite_eq_left h]
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    unfold density
    rw [
      ← ofReal_integral_eq_lintegral_ofReal (SimplexJacobi.integrable u h.2 h.1)
        ((SimplexJacobi.support u).mono fun _ hz => (SimplexJacobi.transition_pos u h.2 hz h.1).le)]
    exact (congrArg ENNReal.ofReal (SimplexJacobi.mass_one u h.2 h.1)).trans ENNReal.ofReal_one
  rw [transition,ite_eq_right h]
  infer_instance

theorem interior (u : Shape (n+1)) (hx : Simplex x) (ht : 0 < t) :
    ∀ᵐ z ∂transition u t x, inside z := by
  rw [transition,ite_eq_left ⟨ht,hx⟩]
  exact (withDensity_absolutelyContinuous _ _).ae_le (SimplexJacobi.interior u)

theorem support (u : Shape (n+1)) (hx : Simplex x) (t : ℝ) :
    ∀ᵐ z ∂transition u t x, Simplex z := by
  by_cases ht : 0 < t
  · exact (interior u hx ht).mono fun _ hz => hz.simplex
  simpa [transition,ht]

theorem integrate (u : Shape (n+1)) (hx : Simplex x) (ht : 0 < t)
    (f : Coord (n+1) → ℝ) :
    ∫ z, f z ∂transition u t x = SimplexJacobi.pair u (fun z => SimplexJacobi.transition u x z t) f := by
  rw [transition,ite_eq_left ⟨ht,hx⟩,integral_withDensity_eq_integral_toReal_smul
    (show Measurable (density u t x) from (density_meas u t).comp (measurable_const.prodMk measurable_id)) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [SimplexJacobi.support u] with z hz
  simp [density,ENNReal.toReal_ofReal (SimplexJacobi.transition_pos u hx hz ht).le]

end FlagAreas.JacobiProcess
