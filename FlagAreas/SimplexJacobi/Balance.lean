module

public import FlagAreas.SimplexJacobi.Operator

/-! Symmetry on monomials via the Dirichlet moment recurrence. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {u : Shape (n+1)} {x y : Coord (n+1)}


theorem lower_sum (p q : Index n) (i : Fin n) (h : p i ≠ 0) :
    lower p i + q = lower (p+q) i := by
  funext j
  by_cases e : j = i
  · subst j
    simp [lower]
    omega
  · simp [lower,e]

theorem gain_mass (u : Shape n) (p q : Index n) (i : Fin n) :
    gain u p i * mass u (lower p i + q) = gain u p i * mass u (lower (p+q) i) := by
  by_cases h : p i = 0
  · simp [gain,h]
  rw [lower_sum p q i h]

theorem exchange (u : Shape (n+1)) (p q : Index (n+1)) (i : Fin (n+1)) :
    gain u p i * mass u (lower p i + q) - gain u q i * mass u (lower q i + p) =
      ((p i : ℝ) - q i) * (sum u + degree (p+q) - 1) * mass u (p+q) := by
  rw [gain_mass,gain_mass u q,add_comm q p]
  by_cases h : (p+q) i = 0
  · simp only [Pi.add_apply,Nat.add_eq_zero_iff] at h
    simp [gain,h.1,h.2]
  rw [mul_assoc ((p i : ℝ) - q i),← lower_balance u (p+q) h]
  simp only [gain,Pi.add_apply,Nat.cast_add]
  ring

theorem balance (u : Shape (n+1)) (p q : Index (n+1)) :
    (∑ i, gain u p i * mass u (lower p i + q)) - loss u (degree p) * mass u (p+q) =
    (∑ i, gain u q i * mass u (lower q i + p)) - loss u (degree q) * mass u (q+p) := by
  have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => exchange u p q i)
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,Finset.sum_sub_distrib,
    ← Nat.cast_sum,← Nat.cast_sum,degree_add] at H
  rw [add_comm q p,loss,loss]
  unfold degree at *
  push_cast at *
  linarith

end FlagAreas.SimplexJacobi
