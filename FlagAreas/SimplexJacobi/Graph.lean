module

public import FlagAreas.SimplexJacobi.Diagonal

/-! The closed self-adjoint Jacobi operator as a graph on real L². -/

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


def Graph (f g : Space u) := ∀ τ, coord g τ = -loss u (degree τ) * coord f τ

theorem Graph.unique {h : Space u} (H : Graph f g) (K : Graph f h) : g = h :=
  ext fun τ => (H τ).trans (K τ).symm

theorem Graph.add {v w : Space u} (H : Graph f g) (K : Graph v w) : Graph (f+v) (g+w) := by
  intro τ
  rw [coord_add,coord_add,H,K,mul_add]

theorem Graph.scale (H : Graph f g) (c : ℝ) : Graph (c • f) (c • g) := by
  intro τ
  rw [coord_scale,coord_scale,H,mul_left_comm]

theorem graph_basis (u : Shape (n+1)) (τ : Index n) :
    Graph (basis u τ) (-loss u (degree τ) • basis u τ) := by
  intro σ
  rw [coord_scale,coord_basis]
  split
  · next h => rw [h]
  · simp

theorem graph_closed (u : Shape (n+1)) : IsClosed {z : Space u × Space u | Graph z.1 z.2} := by
  unfold Graph
  rw [ofPred_forall]
  refine isClosed_iInter fun τ => ?_
  simp only [coord_inner]
  exact isClosed_eq (by fun_prop) (by fun_prop)

theorem parseval (f g : Space u) :
    HasSum (fun τ => coord f τ * coord g τ) ⟪f,g⟫ := by
  simp_rw [coord_inner,real_inner_comm f _]
  exact (basis u).hasSum_inner_mul_inner f g

theorem Graph.symm {v w : Space u} (H : Graph f g) (K : Graph v w) :
    ⟪g,v⟫ = ⟪f,w⟫ := by
  refine (parseval g v).unique ?_
  convert parseval f w using 1
  funext τ
  rw [H,K]
  ring

theorem self_adjoint (f g : Space u) :
    Graph f g ↔ ∀ v w : Space u, Graph v w → ⟪g,v⟫ = ⟪f,w⟫ := by
  refine ⟨fun h _ _ k => h.symm k,fun h τ => ?_⟩
  rw [coord_inner,coord_inner,real_inner_comm g _,h _ _ (graph_basis u τ),
    inner_smul_right,real_inner_comm _ f]

theorem graph_dense (u : Shape (n+1)) : Dense {f : Space u | ∃ g, Graph f g} := by
  intro f
  apply mem_closure_of_tendsto ((basis u).hasSum_repr f)
  filter_upwards with s
  change ∃ g, Graph (∑ i ∈ s, (basis u).repr f i • basis u i) g
  induction s using Finset.induction_on with
  | empty => exact ⟨0,fun τ => by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    obtain ⟨g,hg⟩ := ih
    exact ⟨_,((graph_basis u i).scale _).add hg⟩

end FlagAreas.SimplexJacobi
