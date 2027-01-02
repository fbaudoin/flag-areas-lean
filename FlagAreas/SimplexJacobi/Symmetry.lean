module

public import FlagAreas.SimplexJacobi.Triangular

/-! Symmetry of the Jacobi generator under the Dirichlet law. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {u : Shape (n+1)} {x y : Coord (n+1)}


variable {f g h : Coord (n+1) → ℝ}

def pair (u : Shape (n+1)) (f g : Coord (n+1) → ℝ) :=
  avg u (fun x => f x * g x)

theorem swap (u : Shape (n+1)) (f g : Coord (n+1) → ℝ) :
    pair u f g = pair u g f := by simp only [pair,mul_comm]

theorem add_pair (u : Shape (n+1)) (hf : Poly d f) (hg : Poly m g) (hh : Poly k h) :
    pair u (fun x => f x + g x) h = pair u f h + pair u g h := by
  unfold pair avg
  simp_rw [add_mul]
  exact integral_add (compact_int (hf.mul hh).continuous (support u))
    (compact_int (hg.mul hh).continuous (support u))

theorem scale_pair (u : Shape (n+1)) (c : ℝ) (f g : Coord (n+1) → ℝ) :
    pair u (fun x => c * f x) g = c * pair u f g := by
  simp only [pair,avg,mul_assoc,integral_const_mul]

theorem power_pair (u : Shape (n+1)) (p q : Index (n+1)) :
    pair u (generator u (power p)) (power q) =
      (∑ i, gain u p i * mass u (lower p i + q)) - loss u (degree p) * mass u (p+q) := by
  unfold pair avg
  simp_rw [on_power,sub_mul,Finset.sum_mul,mul_assoc,← power_add]
  have hi (a : ℝ) (l : Index (n+1)) :=
    compact_int ((Poly.mon l le_rfl).scale a).continuous (support u)
  rw [integral_sub (integrable_finsetSum _ (fun i _ => hi _ _)) (hi _ _),
    integral_finsetSum _ (fun i _ => hi _ _)]
  simp_rw [integral_const_mul,← moment]
  rfl

theorem extend_pair (u : Shape (n+1)) (hf : Poly d f) (hg : Poly m g)
    (H : ∀ p : Index (n+1), degree p ≤ d →
      pair u (generator u (power p)) g = pair u (power p) (generator u g)) :
    pair u (generator u f) g = pair u f (generator u g) := by
  induction hf with
  | mon p h => exact H p h
  | add h k ih ik =>
    rw [generator_add u h k,add_pair u (preserves u h) (preserves u k) hg,
      add_pair u h k (preserves u hg),ih,ik]
  | scale c h ih => rw [generator_scale u h,scale_pair,scale_pair,ih]

theorem symmetric (u : Shape (n+1)) (hf : Poly d f) (hg : Poly m g) :
    pair u (generator u f) g = pair u f (generator u g) := by
  apply extend_pair u hf hg
  intro p hp
  rw [swap,swap u (power p)]
  symm
  apply extend_pair u hg (Poly.mon p hp)
  intro q _
  rw [swap u (power q),power_pair,power_pair,balance]

end FlagAreas.SimplexJacobi
