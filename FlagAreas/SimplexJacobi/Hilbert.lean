module

public import FlagAreas.SimplexJacobi.Complete
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

/-! A Hilbert basis of multivariate Jacobi polynomials. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {u : Shape (n+1)} {x y : Coord (n+1)}



open scoped RealInnerProductSpace InnerProductSpace
open Submodule
variable {τ σ : Index n}

abbrev Space (u : Shape (n+1)) := Lp ℝ 2 (distLaw u)

theorem mem_space (u : Shape (n+1)) (τ : Index n) : MemLp (normalized u τ) 2 (distLaw u) := by
  have H := (normalized_poly u τ).continuous
  obtain ⟨C,hC⟩ := compact_simplex.exists_bound_of_continuousOn H.continuousOn
  exact MemLp.of_bound H.measurable.aestronglyMeasurable C ((support u).mono hC)

def vector (u : Shape (n+1)) (τ : Index n) : Space u :=
  (mem_space u τ).toLp _

theorem vector_ae (u : Shape (n+1)) (τ : Index n) :
    (vector u τ : Coord (n+1) → ℝ) =ᵐ[distLaw u] normalized u τ :=
  (mem_space u τ).coeFn_toLp

theorem vector_pair (f : Space u) (τ : Index n) :
    ⟪vector u τ, f⟫ = pair u f (normalized u τ) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vector_ae u τ] with z hz
  rw [Real.inner_apply,hz,mul_comm]

theorem vectors_orthonormal (u : Shape (n+1)) : Orthonormal ℝ (vector u) := by
  rw [orthonormal_iff_ite]
  intro τ σ
  rw [vector_pair,swap,← orthonormal u τ σ]
  apply integral_congr_ae
  filter_upwards [vector_ae u σ] with z hz
  rw [hz]

theorem total (u : Shape (n+1)) : (span ℝ (Set.range (vector u)))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  rw [Submodule.mem_bot]
  apply Lp.ext
  refine EventuallyEq.trans (complete ((Lp.memLp f).integrable (by norm_num)) ?_)
    (Lp.coeFn_zero _ _ _).symm
  intro τ
  rw [← vector_pair]
  exact (Submodule.mem_orthogonal _ f).mp hf _ (subset_span (Set.mem_range_self τ))

def basis (u : Shape (n+1)) : HilbertBasis (Index n) ℝ (Space u) :=
  HilbertBasis.mkOfOrthogonalEqBot (vectors_orthonormal u) (total u)

@[simp] theorem basis_apply (u : Shape (n+1)) (τ : Index n) : basis u τ = vector u τ := by
  rw [basis,HilbertBasis.coe_mkOfOrthogonalEqBot]

theorem repr (f : Space u) (τ : Index n) :
    (basis u).repr f τ = pair u f (normalized u τ) := by
  rw [HilbertBasis.repr_apply_apply,basis_apply,vector_pair]

theorem expansion (f : Space u) :
    HasSum (fun τ => pair u f (normalized u τ) • vector u τ) f := by
  simpa only [repr,basis_apply] using (basis u).hasSum_repr f

end FlagAreas.SimplexJacobi
