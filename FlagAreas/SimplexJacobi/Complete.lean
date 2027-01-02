module

public import FlagAreas.SimplexJacobi.Semigroup
public import FlagAreas.Endpoint.Probability

/-! Completeness of the polynomial eigenfunctions against integrable densities. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {u : Shape (n+1)} {x y : Coord (n+1)}



variable {f : Coord (n+1) → ℝ}

theorem moment_ext (hf : Integrable f (distLaw u))
    (h : ∀ p : Index (n+1), pair u f (power p) = 0) : f =ᵐ[distLaw u] 0 := by
  let Z : Coord (n+1) → ℂ := fun z => ↑(f z)
  have hz : Integrable Z (distLaw u) := hf.ofReal
  have H := weighted_functional measurable_id (support u) hz
  have K := weighted_functional measurable_id (support u) (integrable_const (0:ℂ))
  have e (k : Index (n+1)) :
      weighted (distLaw u) id Z (power k) = weighted (distLaw u) id (fun _ => 0) (power k) := by
    have E := h k
    unfold pair avg at E
    simp only [weighted,Z,id_eq,← Complex.ofReal_mul,integral_complex_ofReal,E,
      Complex.ofReal_zero,zero_mul,integral_zero]
  have he : Z =ᵐ[distLaw u] 0 := by
    apply ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hz
    intro s hs
    have L := H.ext_event K e hs.measurableSet
    rw [weighted_event measurable_id hs.measurableSet,
      weighted_event measurable_id hs.measurableSet] at L
    simpa using L
  filter_upwards [he] with z h
  simpa [Z] using h

theorem poly_int (hf : Integrable f (distLaw u)) {g : Coord (n+1) → ℝ} (hg : Poly d g) :
    Integrable (fun z => f z * g z) (distLaw u) := by
  obtain ⟨C,hC⟩ := compact_simplex.exists_bound_of_continuousOn hg.continuous.continuousOn
  refine (hf.norm.mul_const C).mono' (hf.aestronglyMeasurable.mul
    hg.continuous.measurable.aestronglyMeasurable) ?_
  filter_upwards [support u] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg _)

theorem complete (hf : Integrable f (distLaw u)) (h : ∀ τ, pair u f (normalized u τ) = 0) :
    f =ᵐ[distLaw u] 0 := by
  apply moment_ext hf
  intro p
  let c (τ : Index n) := Real.sqrt (normSq u τ) / normSq u τ * component u τ (power p)
  have e (z : Coord (n+1)) (hz : Simplex z) :
      f z * power p z = ∑ τ ∈ indices n (degree p), c τ * (f z * normalized u τ z) := by
    conv_lhs => rhs; rw [← poly_expansion u (Poly.mon p le_rfl) hz]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hp := Real.sqrt_pos.mpr (normSq_pos u τ)
    unfold c normalized
    field_simp
  unfold pair avg at *
  rw [integral_congr_ae ((support u).mono e),
    integral_finsetSum _ (fun τ _ => (poly_int hf (normalized_poly u τ)).const_mul (c τ))]
  simp only [integral_const_mul,h,mul_zero,Finset.sum_const_zero]

end FlagAreas.SimplexJacobi
