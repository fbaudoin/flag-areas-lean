module

public import FlagAreas.SimplexJacobi.Reconstruction

/-! Reconstruction on the entire closed simplex for arbitrary shapes. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}


open FlagAreas.Koornwinder (indices reference)

variable {u : Shape (n+1)} {x : Coord (n+1)} {τ : Index n} {f g : Coord (n+1) → ℝ}

def component (u : Shape (n+1)) (τ : Index n) (f : Coord (n+1) → ℝ) :=
  avg u (fun x => raw u τ x * f x)

theorem component_add (u : Shape (n+1)) (τ : Index n) (hf : Continuous f) (hg : Continuous g) :
    component u τ (fun z => f z + g z) = component u τ f + component u τ g := by
  unfold component avg
  simp_rw [mul_add]
  exact integral_add (compact_int ((raw_cont u τ).mul hf) (support u))
    (compact_int ((raw_cont u τ).mul hg) (support u))

theorem component_scale (u : Shape (n+1)) (τ : Index n) (c : ℝ) (f : Coord (n+1) → ℝ) :
    component u τ (fun z => c * f z) = c * component u τ f := by
  unfold component avg
  simp_rw [mul_left_comm _ c,integral_const_mul]

theorem component_zero (u : Shape (n+1)) (hf : Poly d f) (h : d < degree τ) :
    component u τ f = 0 := by
  induction hf with
  | mon p hp => exact coefficient_zero _ _ _ (hp.trans_lt h)
  | add h k ih ik => rw [component_add _ _ h.continuous k.continuous,ih,ik,add_zero]
  | scale c _ ih => rw [component_scale,ih,mul_zero]

theorem poly_expansion (u : Shape (n+1)) (hf : Poly d f) (hx : Simplex x) :
    ∑ τ ∈ indices n d, raw u τ x / normSq u τ * component u τ f = f x := by
  apply Spectral.extend (reference n) (Nat.succ_pos n) hx
    (f := fun z => ∑ τ ∈ indices n d, raw u τ z / normSq u τ * component u τ f)
    (Continuous.continuousOn (by fun_prop)) hf.continuous.continuousOn
  intro z hz
  induction hf with
  | mon p hp => exact reconstruction u p hz hp
  | add h k ih ik =>
    simp_rw [component_add _ _ h.continuous k.continuous,mul_add,Finset.sum_add_distrib,ih,ik]
  | scale c _ ih =>
    simp_rw [component_scale,mul_left_comm _ c,← Finset.mul_sum,ih]

end FlagAreas.SimplexJacobi
