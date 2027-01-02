module

public import FlagAreas.SimplexJacobi.Balance

/-! Degree filtration of the Jacobi differential operator. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {u : Shape (n+1)} {x y : Coord (n+1)}


variable {f g : Coord n → ℝ}

theorem gain_poly (u : Shape n) (p : Index n) (h : degree p ≤ d+1) :
    Poly d (fun x => ∑ i, gain u p i * power (lower p i) x) := by
  refine Poly.sum _ (F := fun i x => gain u p i * power (lower p i) x) ?_
  intro i _
  by_cases e : p i = 0
  · simpa [gain,e] using (Poly.const (n := n) (d := d) 0)
  have := degree_lower p e
  exact (Poly.mon _ (by omega)).scale _

theorem preserves (u : Shape n) (hf : Poly d f) : Poly d (generator u f) := by
  induction hf with
  | mon p h =>
    rw [show generator u (power p) = _ from funext (on_power u p)]
    exact (gain_poly u p (by omega)).sub ((Poly.mon p h).scale _)
  | add h k ih ik => rw [generator_add u h k];exact ih.add ik
  | scale c h ih => rw [generator_scale u h];exact ih.scale c

theorem triangular (u : Shape n) (hf : Poly (d+1) f) :
    Poly d (fun x => generator u f x + loss u (d+1) * f x) := by
  induction hf with
  | mon p h =>
    simp_rw [on_power]
    by_cases e : degree p = d+1
    · simp_rw [e,sub_add_cancel]
      exact gain_poly u p h
    have H := Poly.mon p (d := d) (by omega)
    exact ((gain_poly u p h).sub (H.scale _)).add (H.scale _)
  | add h k ih ik =>
    rw [generator_add u h k]
    convert ih.add ik using 1
    funext x
    ring
  | scale c h ih =>
    rw [generator_scale u h]
    convert ih.scale c using 1
    funext x
    ring

theorem kills_constants (u : Shape n) (hf : Poly 0 f) :
    generator u f = fun _ => 0 := by
  induction hf with
  | mon p h =>
    funext x
    have hp : ∀ i, p i = 0 := fun i => Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h)
    simp [on_power,gain,hp,loss,Nat.eq_zero_of_le_zero h]
  | add h k ih ik => simp [generator_add u h k,ih,ik]
  | scale c h ih => simp [generator_scale u h,ih]

end FlagAreas.SimplexJacobi
