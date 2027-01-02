module

public import FlagAreas.SimplexJacobi.Expansion
public import FlagAreas.SimplexJacobi.Projection

/-! Integration of the spectral series against integrable functions. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {u : Shape (n+1)} {x y : Coord (n+1)}



variable {t s : ℝ} {f : Coord (n+1) → ℝ}

theorem term_cont (u : Shape (n+1)) (x : Coord (n+1)) (i : ℕ) (t : ℝ) :
    Continuous (fun z => term u x z i t) :=
  (block_poly u x i).continuous.mul continuous_const

theorem term_int (hx : Simplex x) (ht : 0 < t) (hf : Integrable f (distLaw u)) (i : ℕ) :
    Integrable (fun z => term u x z i t * f z) (distLaw u) := by
  refine (hf.norm.const_mul (bound u t i)).mono'
    ((term_cont u x i t).measurable.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [support u] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (term_bound u hx hz ht le_rfl i) (norm_nonneg _)

theorem summable_integrals (hx : Simplex x) (ht : 0 < t) (hf : Integrable f (distLaw u)) :
    Summable (fun i => ∫ z, ‖term u x z i t * f z‖ ∂distLaw u) := by
  apply Summable.of_norm_bounded ((summable_bound u ht).mul_right (∫ z, ‖f z‖ ∂distLaw u))
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),← integral_const_mul]
  refine integral_mono_ae (term_int hx ht hf i).norm (hf.norm.const_mul _) ?_
  filter_upwards [support u] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (term_bound u hx hz ht le_rfl i) (norm_nonneg _)

theorem integrate_series (hx : Simplex x) (ht : 0 < t) (hf : Integrable f (distLaw u)) :
    pair u (fun z => transition u x z t) f =
      ∑' i, pair u (fun z => block u x z i) f * Real.exp (-loss u i * t) := by
  have H := integral_tsum_of_summable_integral_norm
    (F := fun i z => term u x z i t * f z)
    (term_int hx ht hf) (summable_integrals hx ht hf)
  unfold pair avg
  simp_rw [transition,← tsum_mul_right]
  rw [← H]
  apply tsum_congr
  intro i
  rw [← integral_mul_const]
  exact integral_congr_ae (.of_forall fun z => by unfold term;ring)

theorem integrable (u : Shape (n+1)) (hx : Simplex x) (ht : 0 < t) :
    Integrable (fun z => transition u x z t) (distLaw u) := by
  have hm : AEStronglyMeasurable (fun z => transition u x z t) (distLaw u) :=
    (Measurable.tsum (fun i => (term_cont u x i t).measurable)).aestronglyMeasurable
  refine (integrable_const (∑' i, bound u t i)).mono' hm ?_
  filter_upwards [support u] with z hz
  exact (norm_tsum_le_tsum_norm (term_summable u hx hz ht).norm).trans
    ((term_summable u hx hz ht).norm.tsum_le_tsum (term_bound u hx hz ht le_rfl)
      (summable_bound u ht))

end FlagAreas.SimplexJacobi
