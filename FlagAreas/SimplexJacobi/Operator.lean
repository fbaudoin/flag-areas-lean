module

public import FlagAreas.SimplexJacobi.Derivative

/-! The Jacobi differential operator in barycentric coordinates. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {f g : Coord n → ℝ} {e : ℕ}


def generator (u : Shape n) (f : Coord n → ℝ) (x : Coord n) :=
  ∑ i, (x i * partialAt i (partialAt i f) x + (u i).val * partialAt i f x -
    x i * ((∑ j, x j * partialAt j (partialAt i f) x) + sum u * partialAt i f x))

def gain (u : Shape n) (p : Index n) (i : Fin n) :=
  p i * ((u i).val + p i - 1)

def loss (u : Shape n) (d : ℕ) := (d : ℝ) * (sum u + d - 1)

theorem diagonal (u : Shape n) (p : Index n) (i : Fin n) (x : Coord n) :
    x i * partialAt i (partialAt i (power p)) x + (u i).val * partialAt i (power p) x =
      gain u p i * power (lower p i) x := by
  rw [partial_power i p,partial_scale _ (Poly.mon _ le_rfl),
    mul_left_comm (x i),euler,gain]
  by_cases h : p i = 0
  · simp [h]
  rw [show (lower p i i : ℝ) = p i - 1 by
    simp only [lower,Function.update_self]
    exact Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h) |>.trans (by simp)]
  ring

theorem on_power (u : Shape n) (p : Index n) (x : Coord n) :
    generator u (power p) x =
      (∑ i, gain u p i * power (lower p i) x) - loss u (degree p) * power p x := by
  rw [generator,Finset.sum_sub_distrib]
  simp_rw [diagonal,euler_twice,← add_mul,mul_left_comm (x _) (_ + _),← Finset.mul_sum,euler_sum]
  unfold loss
  ring

theorem generator_add (u : Shape n) (hf : Poly d f) (hg : Poly e g) :
    generator u (fun x => f x + g x) = fun x => generator u f x + generator u g x := by
  funext x
  simp only [generator,partial_add _ hf hg,partial_add _ (partial_poly _ hf) (partial_poly _ hg),
    mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

theorem generator_scale (u : Shape n) (hf : Poly d f) (c : ℝ) :
    generator u (fun x => c * f x) = fun x => c * generator u f x := by
  funext x
  simp only [generator,partial_scale _ hf,partial_scale _ (partial_poly _ hf),
    mul_left_comm _ c,← Finset.mul_sum,← mul_add,← mul_sub]

end FlagAreas.SimplexJacobi
