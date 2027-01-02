module

public import FlagAreas.SimplexJacobi.Finite

/-! Strict positivity of the Jacobi series even when some shapes are below one. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {u : Shape (n+1)} {x y : Coord (n+1)}



variable {t : ℝ}

theorem finite_nonneg (u : Shape (n+1)) (hx : Simplex x) (hy : Simplex y) (d : ℕ)
    (ht : 0 ≤ t) : 0 ≤ finite u x y d t := by
  induction d generalizing t with
  | zero => rw [finite_zero u hx hy];exact zero_le_one
  | succ d ih =>
    refine scalar_compare (f := fun _ => 0) (f' := fun _ => 0) (loss u (d+1))
      (fun s _ => (hasDerivAt_const s (0:ℝ)).hasDerivWithinAt)
      (finite_cascade u x y d) ?_ ?_ ht
    · rw [finite_initial u hx hy]
      exact kernel_nonneg u _ hx hy
    intro s hs
    linarith [mul_nonneg (loss_pos u d).le (ih hs)]

theorem accelerate {L : ℕ → ℝ} {F : ℕ → ℝ → ℝ} (h : Cascade L F) {c : ℝ} (hc : 0 < c) :
    Cascade (fun d => c * L d) (fun d s => F d (c*s)) := by
  intro d t ht
  have H := h d (c*t) (mul_nonneg hc.le ht)
  convert H.comp t (((hasDerivAt_id' t).const_mul c).hasDerivWithinAt)
    (show MapsTo (fun s => c*s) (Ici 0) (Ici 0) from fun s hs => mul_nonneg hc.le hs) using 1
  · rfl
  ring

theorem transition_pos (u : Shape (n+1)) (hx : Simplex x) (hy : Simplex y)
    (ht : 0 < t) : 0 < transition u x y t := by
  let c := 2 / speed u
  have hc : 0 < c := div_pos (by norm_num) (speed_pos u)
  refine cascade_pos (accelerate (finite_cascade u x y) hc) ?_
    (fun s _ => finite_zero u hx hy _) (fun d s hs => finite_nonneg u hx hy d (mul_nonneg hc.le hs))
    (div_pos ht hc) ?_
  · intro i
    apply le_trans _ (mul_le_mul_of_nonneg_left (loss_bound u i) hc.le)
    rw [← mul_assoc,show c * speed u = 2 from div_mul_cancel₀ _ (speed_pos u).ne']
  · rw [mul_div_cancel₀ _ hc.ne']
    exact finite_limit u hx hy ht

end FlagAreas.SimplexJacobi
