module

public import FlagAreas.SimplexJacobi.Integrate

/-! Mass, action on eigenfunctions and pointwise composition at positive times. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {u : Shape (n+1)} {x y : Coord (n+1)}



variable {t s : ℝ}

theorem action (u : Shape (n+1)) (hx : Simplex x) (ht : 0 < t)
    (y : Coord (n+1)) (d : ℕ) :
    pair u (fun z => transition u x z t) (fun z => block u y z d) = term u x y d t := by
  rw [integrate_series hx ht (compact_int (block_poly u y d).continuous (support u)),
    tsum_eq_single d]
  · simp [projection,term]
  intro i hi
  simp [projection,hi]

theorem mass_one (u : Shape (n+1)) (hx : Simplex x) (ht : 0 < t) :
    avg u (fun z => transition u x z t) = 1 := by
  have H := action u hx ht x 0
  rw [term,block_zero u hx hx] at H
  simp only [loss,Nat.cast_zero,zero_mul,neg_zero,Real.exp_zero,mul_one] at H
  rw [← H]
  apply integral_congr_ae
  filter_upwards [support u] with z hz
  simp [block_zero u hx hz]

theorem eigenfunction (u : Shape (n+1)) (hx : Simplex x) (ht : 0 < t) (σ : Index n) :
    pair u (fun z => transition u x z t) (normalized u σ) =
      normalized u σ x * Real.exp (-loss u (degree σ) * t) := by
  rw [integrate_series hx ht (compact_int (normalized_poly u σ).continuous (support u)),
    tsum_eq_single (degree σ)]
  · simp [project_mode]
  intro i hi
  simp [project_mode,Ne.symm hi]

theorem semigroup (u : Shape (n+1)) (hx : Simplex x) (hy : Simplex y)
    (ht : 0 < t) (hs : 0 < s) :
    ∫ z, transition u x z t * transition u z y s ∂distLaw u = transition u x y (t+s) := by
  simp_rw [transition_symm u _ y s]
  change pair u (fun z => transition u x z t) (fun z => transition u y z s) = _
  rw [integrate_series hx ht (integrable u hy hs),transition]
  apply tsum_congr
  intro i
  rw [swap,action u hy hs,term,term,block_symm,mul_assoc,← Real.exp_add]
  ring_nf

end FlagAreas.SimplexJacobi
