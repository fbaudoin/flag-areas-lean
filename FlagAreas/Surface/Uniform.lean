module

public import FlagAreas.Surface.Radial

/-! Squared moduli under normalized spherical volume have the uniform simplex law. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Surface

variable {n : ℕ} {u : Coord n} {μ : Measure (Coord n)}

def area (n : ℕ) := (volume : Measure (E n)).toSphere

def sigma (n : ℕ) := (area n univ)⁻¹ • area n

instance : IsFiniteMeasure (area n) := by unfold area;infer_instance

theorem area_moment (hn : 0 < n) (hu : ∀ i, 0 ≤ u i) :
    (∫ x, mon u (squared x) ∂area n) = 2 * (scale n : ℝ) * π^n * normConst u := by
  have H := (sphere_integral hn hu).symm.trans (gaussian hu)
  have hg := Real.Gamma_pos_of_pos (total_pos hn hu)
  unfold area normConst
  field_simp
  linear_combination 2 * H

theorem area_real (hn : 0 < n) :
    (area n).real univ = 2 * (scale n : ℝ) * π^n * normConst (0 : Coord n) := by
  simpa [mon] using area_moment hn (u := (0 : Coord n)) (fun _ => le_rfl)

theorem area_pos (hn : 0 < n) : 0 < (area n).real univ := by
  rw [area_real hn]
  exact mul_pos (mul_pos (mul_pos (by norm_num) (scale_pos _)) (pow_pos pi_pos _))
    (normConst_pos hn (fun i => le_rfl))

theorem probability (hn : 0 < n) : IsProbabilityMeasure (sigma n) := by
  constructor
  rw [sigma,smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel
    (ENNReal.toReal_pos_iff.mp (area_pos hn)).1.ne' (measure_ne_top _ _)]

theorem sigma_moment (hn : 0 < n) (hu : ∀ i, 0 ≤ u i) :
    (∫ x, mon u (squared x) ∂sigma n) = normConst u / normConst (0 : Coord n) := by
  rw [sigma,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,area_moment hn hu,
    ← Measure.real_def,area_real hn]
  have hs := scale_pos n
  have hc := normConst_pos hn (v := (0 : Coord n)) (fun _ => le_rfl)
  field_simp

theorem squared_simplex (x : Sphere n) : Simplex (squared x) := by
  have he : ∑ j, squared x j = 1 := by
    change ∑ j, ‖x.val j‖^2 = 1
    rw [← PiLp.norm_sq_eq_of_L2,mem_sphere_zero_iff_norm.mp x.property,one_pow]
  have hn (i) : 0 ≤ squared x i := sq_nonneg _
  refine ⟨fun i => ⟨hn i,?_⟩,he⟩
  exact (Finset.single_le_sum (f := squared x) (fun j _ => hn j) (Finset.mem_univ _)).trans_eq he

theorem squared_moment (hn : 0 < n) (ref : Reference μ) (k : Index n) :
    (∫ x, power k (squared x) ∂sigma n) = ∫ y, power k y ∂law 0 μ := by
  rw [ref.moment _ _ hn,mass]
  have hp : params (0 : Coord n) = 0 := by ext;simp [params]
  rw [hp,← sigma_moment hn (u := shifted 0 k) (fun i => by unfold shifted;positivity)]
  simp [mon,power,shifted]

theorem uniform [IsFiniteMeasure μ] (hn : 0 < n) (ref : Reference μ) :
    (sigma n).map squared = law 0 μ := by
  have := probability hn
  have := ref.probability 0 hn
  have F := weighted_functional squared_cont.measurable (P := sigma n)
    (.of_forall squared_simplex) (integrable_const (1:ℂ))
  have G := weighted_functional measurable_id (P := law 0 μ)
    ((ref.law_inside 0).mono fun _ hx => hx.simplex) (integrable_const (1:ℂ))
  have he (k : Index n) : weighted (sigma n) squared (fun _ => 1) (power k) =
      weighted (law 0 μ) id (fun _ => 1) (power k) := by
    simp [weighted,integral_complex_ofReal,squared_moment hn ref]
  ext s hs
  rw [Measure.map_apply squared_cont.measurable hs]
  have H := F.ext_event G he hs
  rw [weighted_event squared_cont.measurable hs,weighted_event measurable_id hs] at H
  have h : (sigma n).real (squared ⁻¹' s) = (law 0 μ).real s := by simpa using H
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

end FlagAreas.Surface
