module

public import FlagAreas.SimplexJacobi.Symmetry

/-! The eigenfunction equation on the closed simplex, including the boundary. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {u : Shape (n+1)} {x y : Coord (n+1)}



theorem lower_component (u : Shape (n+1)) (τ σ : Index n) (h : degree σ < degree τ) :
    component u σ (generator u (raw u τ)) = 0 := by
  change pair u (raw u σ) (generator u (raw u τ)) = 0
  rw [← symmetric u (raw_poly u σ) (raw_poly u τ),swap]
  exact component_zero u (preserves u (raw_poly u σ)) h

theorem raw_eigen (u : Shape (n+1)) (τ : Index n) (hx : Simplex x) :
    generator u (raw u τ) x = -loss u (degree τ) * raw u τ x := by
  have H := raw_poly u τ
  cases h : degree τ with
  | zero =>
    rw [h] at H
    simp [kills_constants u H,loss]
  | succ d =>
    rw [h] at H
    have e := poly_expansion u (triangular u H) hx
    rw [Finset.sum_eq_zero] at e
    · linarith
    intro σ hσ
    have hlt : degree σ < degree τ := by rw [h];exact Nat.lt_succ_of_le ((mem_indices σ d).mp hσ)
    rw [component_add u σ (preserves u H).continuous (H.scale _).continuous,
      component_scale,lower_component u τ σ hlt]
    have hz : component u σ (raw u τ) = 0 :=
      (swap u (raw u σ) (raw u τ)).trans (component_zero u (raw_poly u σ) hlt)
    rw [hz,mul_zero,add_zero,mul_zero]

theorem eigen (u : Shape (n+1)) (τ : Index n) (hx : Simplex x) :
    generator u (normalized u τ) x = -loss u (degree τ) * normalized u τ x := by
  rw [show normalized u τ = fun z => (Real.sqrt (normSq u τ))⁻¹ * raw u τ z from
    funext fun _ => div_eq_inv_mul _ _,generator_scale u (raw_poly u τ)]
  simp only [raw_eigen u τ hx]
  ring

end FlagAreas.SimplexJacobi
