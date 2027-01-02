module

public import FlagAreas.SimplexJacobi.Moments

/-! Coordinate derivatives of simplex polynomials in the ambient space. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {u : Shape (n+1)} {x y : Coord (n+1)}


variable {f g : Coord n → ℝ} {e : ℕ}

def partialAt (i : Fin n) (f : Coord n → ℝ) (x : Coord n) :=
  deriv (fun z => f (Function.update x i z)) (x i)

theorem power_deriv (i : Fin n) (p : Index n) (x : Coord n) :
    HasDerivAt (fun z => power p (Function.update x i z))
      ((p i : ℝ) * power (lower p i) x) (x i) := by
  let c := ∏ j ∈ Finset.univ.erase i, x j ^ p j
  have E : (fun z => power p (Function.update x i z)) = fun z => z^(p i) * c := by
    funext z
    rw [power,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have F : power (lower p i) x = x i ^ (p i - 1) * c := by
    rw [power,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),lower,Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [E,F,← mul_assoc]
  exact (hasDerivAt_pow (p i) (x i)).mul_const c

theorem partial_power (i : Fin n) (p : Index n) :
    partialAt i (power p) = fun x => (p i : ℝ) * power (lower p i) x :=
  funext fun x => (power_deriv i p x).deriv

theorem differentiable (hf : Poly d f) (i : Fin n) (x : Coord n) :
    DifferentiableAt ℝ (fun z => f (Function.update x i z)) (x i) := by
  induction hf with
  | mon p _ => exact (power_deriv i p x).differentiableAt
  | add _ _ h k => exact h.add k
  | scale c _ h => exact h.const_mul c

theorem partial_add (i : Fin n) (hf : Poly d f) (hg : Poly e g) :
    partialAt i (fun x => f x + g x) = fun x => partialAt i f x + partialAt i g x :=
  funext fun x => ((differentiable hf i x).hasDerivAt.add (differentiable hg i x).hasDerivAt).deriv

theorem partial_scale (i : Fin n) (hf : Poly d f) (c : ℝ) :
    partialAt i (fun x => c * f x) = fun x => c * partialAt i f x :=
  funext fun x => ((differentiable hf i x).hasDerivAt.const_mul c).deriv


theorem partial_poly (i : Fin n) (hf : Poly d f) : Poly d (partialAt i f) := by
  induction hf with
  | mon p hp =>
    rw [partial_power]
    by_cases h : p i = 0
    · simpa [h] using (Poly.const (n := n) (d := d) 0)
    exact (Poly.mon (lower p i) (by have := degree_lower p h;omega)).scale _
  | add h k ih ik => rw [partial_add _ h k];exact ih.add ik
  | scale c h ih => rw [partial_scale _ h];exact ih.scale c

theorem euler (p : Index n) (x : Coord n) (i : Fin n) :
    x i * partialAt i (power p) x = p i * power p x := by
  rw [partial_power]
  by_cases h : p i = 0
  · simp [h]
  rw [mul_comm, mul_assoc,power_lower p x h]

theorem euler_sum (p : Index n) (x : Coord n) :
    (∑ i, x i * partialAt i (power p) x) = degree p * power p x := by
  simp only [euler,degree,Nat.cast_sum,Finset.sum_mul]

theorem euler_twice (p : Index n) (x : Coord n) (i : Fin n) :
    (∑ j, x j * partialAt j (partialAt i (power p)) x) =
      ((degree p : ℝ)-1) * partialAt i (power p) x := by
  simp_rw [partial_power i p,partial_scale _ (Poly.mon _ le_rfl),
    mul_left_comm (x _) (p i : ℝ),← Finset.mul_sum,euler_sum]
  by_cases h : p i = 0
  · simp [h]
  rw [← degree_lower p h]
  push_cast
  ring

end FlagAreas.SimplexJacobi
