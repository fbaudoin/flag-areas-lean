module

public import FlagAreas.SimplexJacobi.Kernel

/-! Pure-death recurrence for projection onto any Jacobi eigenfunction. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {u : Shape (n+1)} {x y : Coord (n+1)}



theorem component_generator (u : Shape (n+1)) (τ : Index n) {f : Coord (n+1) → ℝ}
    (hf : Poly d f) :
    component u τ (generator u f) = -loss u (degree τ) * component u τ f := by
  change pair u (raw u τ) (generator u f) = -loss u (degree τ) * pair u (raw u τ) f
  rw [← symmetric u (raw_poly u τ) hf,← scale_pair]
  apply integral_congr_ae
  filter_upwards [support u] with z hz
  exact congrArg (· * f z) (raw_eigen u τ hz)

theorem power_recurrence (u : Shape (n+1)) (τ : Index n) (p : Index (n+1)) :
    ∑ i, gain u p i * component u τ (power (lower p i)) =
      (loss u (degree p) - loss u (degree τ)) * component u τ (power p) := by
  have E := component_generator u τ (Poly.mon p le_rfl)
  let F (i : Fin (n+1)) (z : Coord (n+1)) := raw u τ z * (gain u p i * power (lower p i) z)
  have hi (i : Fin (n+1)) : Integrable (F i) (distLaw u) :=
    compact_int ((raw_poly u τ).mul ((Poly.mon (lower p i) le_rfl).scale _)).continuous (support u)
  have hj := compact_int ((raw_poly u τ).mul ((Poly.mon p le_rfl).scale (loss u (degree p)))).continuous (support u)
  unfold component avg at *
  simp_rw [on_power,mul_sub,Finset.mul_sum] at E
  rw [integral_sub (integrable_finsetSum _ (fun i _ => hi i)) hj,
    integral_finsetSum _ (fun i _ => hi i)] at E
  dsimp only [F] at E
  simp_rw [mul_left_comm (raw u τ _) (gain u p _),mul_left_comm (raw u τ _) (loss u _),
    integral_const_mul] at E
  linarith

theorem down_recurrence (u : Shape (n+1)) (τ : Index n) (p : Index (n+1)) :
    (sum u + degree p - 1) * down (coeff u (raw u τ)) p =
      (loss u (degree p) - loss u (degree τ)) * coeff u (raw u τ) p := by
  have he (l : Index (n+1)) :
      coeff u (raw u τ) l * mass u l = component u τ (power l) :=
    div_mul_cancel₀ _ (mass_pos u l).ne'
  apply mul_right_cancel₀ (mass_pos u p).ne'
  rw [mul_assoc (_ - loss _ _),he,← power_recurrence,down,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← he,gain]
  by_cases h : p i = 0
  · simp [h]
  rw [mul_comm (coeff _ _ _) (mass _ _),← mul_assoc, mul_assoc (p i : ℝ),← mul_assoc (_ + _ - 1) (mass _ _) _,lower_balance u p h]
  ring

theorem recurrence (u : Shape (n+1)) (τ : Index n) (hx : Simplex x) (d : ℕ) :
    loss u (d+1) * component u τ (kernel u d x) =
      (loss u (d+1) - loss u (degree τ)) * component u τ (kernel u (d+1) x) := by
  let f := coeff u (raw u τ)
  have he : draw x (d+1) 0 (fun p => (sum u + ↑(d+1) - 1) * down f p) =
      draw x (d+1) 0 (fun p => (loss u (d+1) - loss u (degree τ)) * f p) := by
    apply draw_congr
    intro p hp
    rw [show degree (0 : Index (n+1)) = 0 by simp [degree],zero_add] at hp
    rw [← hp,down_recurrence]
  rw [draw_scale,draw_scale,draw_down x d hx] at he
  change loss u (d+1) * pair u (raw u τ) _ = _ * pair u (raw u τ) _
  rw [kernel_test u _ _ (raw_poly u τ),kernel_test u _ _ (raw_poly u τ),← he]
  unfold f loss
  push_cast
  ring

end FlagAreas.SimplexJacobi
