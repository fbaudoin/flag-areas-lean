module

public import FlagAreas.SimplexJacobi.Resolvent

/-! Finite multiplicities and a polynomial core for the closed Jacobi operator. -/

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


theorem eigenspace (f : Space u) (d : ℕ) :
    Graph f (-loss u d • f) ↔ ∀ τ, degree τ ≠ d → coord f τ = 0 := by
  constructor
  · intro H τ h
    have e := H τ
    rw [coord_scale] at e
    by_contra hn
    exact h ((loss_strict u).injective (neg_injective (mul_right_cancel₀ hn e.symm)))
  intro h τ
  rw [coord_scale]
  by_cases e : degree τ = d
  · rw [e]
  rw [h τ e,mul_zero,mul_zero]

theorem finite_eigen (H : Graph f (-loss u d • f)) :
    f = ∑ τ ∈ level n d, coord f τ • basis u τ := by
  have K := (basis u).hasSum_repr f
  refine K.tsum_eq.symm.trans (tsum_eq_sum (s := level n d) ?_)
  intro τ hτ
  rw [show (basis u).repr f τ = 0 from (eigenspace f d).mp H τ (mt (mem_level τ d).mpr hτ),
    zero_smul]

def core (u : Shape (n+1)) : Submodule ℝ (Space u × Space u) :=
  span ℝ (Set.range fun τ => (basis u τ,-loss u (degree τ) • basis u τ))

theorem closure_core (u : Shape (n+1)) :
    closure (core u : Set (Space u × Space u)) = {z | Graph z.1 z.2} := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (graph_closed u)
    intro z hz
    change Graph z.1 z.2
    exact Submodule.span_induction (p := fun v _ => Graph v.1 v.2)
      (by rintro _ ⟨τ,rfl⟩;exact graph_basis u τ) (fun τ => by simp)
      (fun _ _ _ _ h k => h.add k) (fun c _ _ h => h.scale c) hz
  · rintro ⟨f,g⟩ (H : Graph f g)
    have h := ((basis u).hasSum_repr f).prodMk ((basis u).hasSum_repr g)
    apply mem_closure_of_tendsto h
    filter_upwards with s
    apply Submodule.sum_mem
    intro τ _
    have hτ : (basis u τ,-loss u (degree τ) • basis u τ) ∈ core u :=
      subset_span (Set.mem_range_self τ)
    have e := (core u).smul_mem (coord f τ) hτ
    change (coord f τ • basis u τ,coord g τ • basis u τ) ∈ core u
    rw [H τ,mul_comm,mul_smul]
    exact e

end FlagAreas.SimplexJacobi
