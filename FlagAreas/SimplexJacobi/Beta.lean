module

public import FlagAreas.Koornwinder.Family

/-! Beta factors for arbitrary positive Dirichlet shapes. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}


abbrev Shape (n : ℕ) := Fin n → {a : ℝ // 0 < a}

def sum (u : Shape n) := ∑ i, (u i).val

theorem sum_pos (u : Shape (n+1)) : 0 < sum u :=
  Finset.sum_pos (fun i _ => (u i).property) Finset.univ_nonempty

def first (u : Shape (n+2)) := (u 0).val

def last (u : Shape (n+2)) := sum (rest u)

theorem first_pos (u : Shape (n+2)) : 0 < first u := (u 0).property

theorem last_pos (u : Shape (n+2)) : 0 < last u := sum_pos _

theorem sum_eq (u : Shape (n+2)) : sum u = first u + last u := Fin.sum_univ_succ _

def segmentLaw (a b : ℝ) :=
  (volume.restrict (Ioo (0:ℝ) 1)).withDensity
    (fun z => ENNReal.ofReal (Jacobi.density a b z / beta a b))

variable {a b : ℝ}

theorem density_nonneg (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ z ∂volume.restrict (Ioo (0:ℝ) 1), 0 ≤ Jacobi.density a b z / beta a b := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact div_nonneg (mul_nonneg (rpow_nonneg hz.1.le _) (rpow_nonneg (sub_nonneg.mpr hz.2.le) _))
    (beta_pos ha hb).le

theorem segment_prob (ha : 0 < a) (hb : 0 < b) : IsProbabilityMeasure (segmentLaw a b) := by
  have H : Integrable (Jacobi.density a b) (volume.restrict (Ioo (0:ℝ) 1)) :=
    .of_integral_ne_zero ((beta_real a b ha hb).trans_ne (beta_pos ha hb).ne')
  constructor
  rw [segmentLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (H.div_const _) (density_nonneg ha hb),integral_div]
  unfold Jacobi.density
  rw [beta_real a b ha hb,div_self (beta_pos ha hb).ne',ENNReal.ofReal_one]

theorem segment_pair (ha : 0 < a) (hb : 0 < b) (f : ℝ → ℝ) :
    (∫ z, f z ∂segmentLaw a b) = pair a b f / beta a b := by
  rw [segmentLaw,integral_withDensity_eq_integral_toReal_smul
    (by unfold Jacobi.density;fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top),
    pair,← integral_div]
  apply integral_congr_ae
  filter_upwards [density_nonneg ha hb] with z hz
  rw [ENNReal.toReal_ofReal hz,smul_eq_mul]
  ring

end FlagAreas.SimplexJacobi
