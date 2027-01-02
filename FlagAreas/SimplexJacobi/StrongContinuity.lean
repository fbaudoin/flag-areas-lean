module

public import FlagAreas.SimplexJacobi.EvolutionL2

/-! Dominated convergence of Jacobi coordinates and strong continuity at all times. -/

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


theorem square_sum (f : Space u) : HasSum (fun τ => ‖coord f τ‖^2) (‖f‖^2) := by
  simp_rw [coord_inner]
  exact (basis u).hasSum_norm_inner_sq f

theorem coord_tendsto {α : Type*} {l : Filter α} {F : α → Space u} (h : Tendsto F l (𝓝 f))
    (τ : Index n) : Tendsto (fun z => coord (F z) τ) l (𝓝 (coord f τ)) := by
  simp_rw [coord_inner]
  exact tendsto_const_nhds.inner h

theorem dominated {α : Type*} {l : Filter α} {F : α → Space u}
    (h : ∀ τ, Tendsto (fun z => coord (F z) τ) l (𝓝 (coord f τ)))
    (v : Space u) (hf : ∀ τ, ‖coord f τ‖ ≤ ‖coord v τ‖)
    (hb : ∀ᶠ z in l, ∀ τ, ‖coord (F z) τ‖ ≤ ‖coord v τ‖) : Tendsto F l (𝓝 f) := by
  have H := tendsto_tsum_of_dominated_convergence
    (f := fun z τ => ‖coord (F z - f) τ‖^2) (g := fun _ => 0)
    ((square_sum v).summable.mul_left 4)
    (fun τ => by simpa [coord_sub] using ((h τ).sub (tendsto_const_nhds (x := coord f τ))).norm.pow 2)
    (by
      filter_upwards [hb] with z hz τ
      rw [Real.norm_of_nonneg (sq_nonneg _),coord_sub]
      have h' := (norm_sub_le (coord (F z) τ) (coord f τ)).trans
        (add_le_add (hz τ) (hf τ))
      nlinarith [norm_nonneg (coord (F z) τ - coord f τ),norm_nonneg (coord v τ)])
  simp_rw [fun z => (square_sum (F z - f)).tsum_eq,tsum_zero] at H
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using H.sqrt

theorem strong_continuity (f : Space u) : Continuous (fun t => evolution u t f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have h : ∀ τ, Tendsto (fun z => coord (evolution u z f) τ) (𝓝 t)
      (𝓝 (coord (evolution u t f) τ)) := by
    intro τ
    simp_rw [evolution_coord,damping]
    exact Continuous.tendsto (by fun_prop) t
  have H (z : ℝ) (τ : Index n) : ‖coord (evolution u z f) τ‖ ≤ ‖coord f τ‖ := by
    rw [evolution_coord,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (damping_bound u z τ)
  exact dominated h f (H t) (.of_forall H)

end FlagAreas.SimplexJacobi
