module

public import FlagAreas.Surface.Gauss

/-! The same integrals via the radial disintegration of Euclidean volume. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Surface

variable {n : ℕ} {u : Coord n} {μ : Measure (Coord n)}

def radial (u : Coord n) (r : ℝ) := r ^ (2 * ∑ i, u i) * exp (-r^2)

def squared (x : Sphere n) := masses (row x.val)

theorem squared_cont : Continuous (squared (n := n)) := by
  have hc := (row_cont (n := n)).comp (continuous_subtypeVal (p := fun x => x ∈ Sphere n))
  exact continuous_pi fun i => ((continuous_apply i).comp hc).norm.pow 2

theorem split (u : Coord n) (x : Sphere n) {r : ℝ} (hr : 0 < r) :
    integrand u (r • x.val) = mon u (squared x) * radial u r := by
  have hx := mem_sphere_zero_iff_norm.mp x.property
  have he : row (r • x.val) = r • row x.val := rfl
  rw [integrand,norm_smul,hx,mul_one,Real.norm_of_nonneg hr.le,he,radial,← mul_assoc]
  congr 1
  unfold mon squared masses
  rw [Finset.mul_sum,Real.rpow_sum_of_pos hr,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hr.le,mul_pow,Real.mul_rpow
    (sq_nonneg _) (sq_nonneg _),mul_comm]
  norm_cast
  rw [← Real.rpow_natCast_mul hr.le]
  norm_num

theorem radial_integral (hn : 0 < n) (hu : ∀ i, 0 ≤ u i) :
    (∫ r : Ioi (0 : ℝ), radial u r ∂Measure.volumeIoiPow (Module.finrank ℝ (E n) - 1)) =
      (1/2) * Gamma (total u) := by
  let d := 2*n-1
  have hd : (d:ℝ) = 2*(n:ℝ)-1 := by
    unfold d
    rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]
    push_cast
    rfl
  have H := integral_rpow_mul_exp_neg_rpow (p := 2) (q := 2*total u-1)
    (by norm_num) (by linarith [total_pos hn hu])
  rw [show (2*total u-1+1)/2 = total u by ring] at H
  rw [dim,← H]
  simp only [Measure.volumeIoiPow,ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi (fun r => Real.toNNReal (r ^ d) • radial u r)]
  · refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr' : 0 < r := hr
    rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hr'.le _),smul_eq_mul,radial,
      ← mul_assoc,Real.rpow_two,← Real.rpow_natCast,← Real.rpow_add hr',hd,total]
    ring_nf
  exact (measurable_subtypeVal.pow_const _).real_toNNReal

theorem sphere_integral (hn : 0 < n) (hu : ∀ i, 0 ≤ u i) :
    (∫ x : E n, integrand u x) =
    (∫ x : Sphere n, mon u (squared x) ∂(volume : Measure (E n)).toSphere) *
      ((1/2) * Gamma (total u)) := by
  have : NeZero n := ⟨hn.ne'⟩
  let V := (volume : Measure (E n))
  let e := homeomorphUnitSphereProd (E n)
  let f (z : Sphere n × Ioi (0 : ℝ)) := integrand u (e.symm z).val
  have H := V.measurePreserving_homeomorphUnitSphereProd.integral_comp
    (Homeomorph.measurableEmbedding _) f
  simp only [f,e,Homeomorph.symm_apply_apply] at H
  rw [integral_subtype_comap (measurableSet_singleton _).compl (integrand u),
    restrict_compl_singleton] at H
  rw [← radial_integral hn hu,← integral_prod_mul]
  refine H.trans (integral_congr_ae ?_)
  filter_upwards with z
  exact split u z.1 z.2.2

end FlagAreas.Surface
