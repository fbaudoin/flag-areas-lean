module

public import FlagAreas.SimplexJacobi.Graph

/-! The closed graph agrees with the differential expression on polynomial tests. -/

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

variable {f g : Space u}


variable {p q : Coord (n+1) → ℝ}

theorem coord_eq (f : Space u) (τ : Index n) : coord f τ = pair u f (normalized u τ) :=
  repr _ _

theorem poly_mem (u : Shape (n+1)) (hp : Poly d p) : MemLp p 2 (distLaw u) := by
  obtain ⟨C,hC⟩ := compact_simplex.exists_bound_of_continuousOn hp.continuous.continuousOn
  exact MemLp.of_bound hp.continuous.measurable.aestronglyMeasurable C ((support u).mono hC)

theorem inner_test (f : Space u) (hp : Poly d p) :
    ⟪f,(poly_mem u hp).toLp p⟫ = pair u f p := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(poly_mem u hp).coeFn_toLp] with z hz
  rw [Real.inner_apply,hz]

theorem graph_poly (u : Shape (n+1)) (hp : Poly d p) :
    Graph ((poly_mem u hp).toLp p) ((poly_mem u (preserves u hp)).toLp _) := by
  intro τ
  rw [coord_inner,coord_inner]
  rw [inner_test _ (preserves u hp),inner_test _ hp,basis_apply]
  have H (q : Coord (n+1) → ℝ) : pair u (vector u τ) q = pair u (normalized u τ) q := by
    apply integral_congr_ae
    filter_upwards [vector_ae u τ] with z hz
    rw [hz]
  rw [H,H,← symmetric u (normalized_poly u τ) hp,← scale_pair]
  apply integral_congr_ae
  filter_upwards [support u] with z hz
  rw [eigen u τ hz]

theorem weak_iff (f g : Space u) : Graph f g ↔
    ∀ d (p : Coord (n+1) → ℝ), Poly d p → pair u g p = pair u f (generator u p) := by
  constructor
  · intro H d p hp
    rw [← inner_test g hp,← inner_test f (preserves u hp)]
    exact H.symm (graph_poly u hp)
  intro h τ
  rw [coord_eq,coord_eq,h _ _ (normalized_poly u τ),swap u f (normalized u τ),← scale_pair,swap]
  apply integral_congr_ae
  filter_upwards [support u] with z hz
  rw [eigen u τ hz]

end FlagAreas.SimplexJacobi
