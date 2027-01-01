module

public import FlagAreas.Simplex.Reference

/-! Dirichlet probabilities with parameters 1 + |uᵢ|. -/

open Filter Topology MeasureTheory Set Real
open FlagAreas.Endpoint

@[expose] public noncomputable section

namespace FlagAreas.Dirichlet

variable {n : ℕ}

variable (u : Coord n) (k : Index n)

def params : Coord n := fun i => |u i|

def shifted : Coord n := fun i => |u i| + k i

def weight (x : Coord n) := mon (params u) x / normConst (params u)

def mass := normConst (shifted u k) / normConst (params u)

def law (μ : Measure (Coord n)) := μ.withDensity fun x => ENNReal.ofReal (weight u x)

theorem base_pos (hn : 0 < n) : 0 < normConst (params u) :=
  normConst_pos hn (fun _i => abs_nonneg _)

theorem mass_pos (hn : 0 < n) : 0 < mass u k :=
  div_pos (normConst_pos hn (fun i => by unfold shifted; positivity)) (base_pos u hn)

@[fun_prop] theorem weight_meas : Measurable (weight u) := by
  unfold weight mon
  fun_prop

theorem weight_pos (hn : 0 < n) {x : Coord n} (hx : inside x) : 0 < weight u x :=
  div_pos (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hx.1 i) _) (base_pos u hn)

variable {μ : Measure (Coord n)}

theorem Reference.probability (h : Reference μ) (hn : 0 < n) :
    IsProbabilityMeasure (law u μ) := by
  have E : (∫ x, weight u x ∂μ) = 1 := by
    unfold weight
    rw [integral_div,h.integral (params u) (fun j => abs_nonneg _),div_self (base_pos u hn).ne']
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero
      (E.trans_ne one_ne_zero)) (h.support.mono fun _ hx => (weight_pos u hn hx).le),E,
      ENNReal.ofReal_one]

theorem Reference.law_inside (h : Reference μ) : ∀ᵐ x ∂law u μ, inside x :=
  (withDensity_absolutelyContinuous _ _).ae_le h.support

theorem Reference.moment (h : Reference μ) (hn : 0 < n) :
    (∫ x, power k x ∂law u μ) = mass u k := by
  rw [law,integral_withDensity_eq_integral_toReal_smul (weight_meas u).ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top),mass,← h.integral (shifted u k)
      (fun i => by unfold shifted; positivity),← integral_div]
  apply integral_congr_ae
  filter_upwards [h.support] with x hx
  rw [ENNReal.toReal_ofReal (weight_pos u hn hx).le,smul_eq_mul,weight,div_mul_eq_mul_div]
  unfold mon power shifted params
  rw [← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [Real.rpow_add (hx.1 i),Real.rpow_natCast]

theorem mass_zero (hn : 0 < n) : mass u 0 = 1 := by
  have h : shifted u 0 = params u := by ext; simp [shifted,params]
  rw [mass,h,div_self (base_pos u hn).ne']

end FlagAreas.Dirichlet
