module

public import FlagAreas.SimplexJacobi.Approximation

/-! Finite positive symmetric kernels and convergence on polynomial tests. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {u : Shape (n+1)} {x y : Coord (n+1)}



def kernel (u : Shape n) (d : ℕ) (x y : Coord n) : ℝ :=
  draw x d 0 (fun l => power l y / mass u l)

theorem kernel_symm (u : Shape n) (d : ℕ) (x y : Coord n) :
    kernel u d x y = kernel u d y x := by
  simp only [kernel,div_eq_mul_inv,draw_power]
  rw [mul_comm x y]
  simp [power]

theorem kernel_poly (u : Shape n) (d : ℕ) (x : Coord n) : Poly d (kernel u d x) := by
  rw [show kernel u d x = fun z => kernel u d z x from funext (kernel_symm u d x)]
  exact draw_poly _ _ _

theorem kernel_nonneg (u : Shape (n+1)) (d : ℕ) (hx : Simplex x) (hy : Simplex y) :
    0 ≤ kernel u d x y :=
  (draw_zero x d 0).ge.trans (draw_mono x d 0 _ _ hx fun l _ =>
    div_nonneg (power_bound y l hy).1 (mass_pos u l).le)

variable {f : Coord (n+1) → ℝ}

def coeff (u : Shape (n+1)) (f : Coord (n+1) → ℝ) (p : Index (n+1)) :=
  pair u f (power p) / mass u p

theorem kernel_test (u : Shape (n+1)) (x : Coord (n+1)) (d : ℕ) (hf : Poly m f) :
    pair u f (kernel u d x) = draw x d 0 (coeff u f) := by
  let F (l : Index (n+1)) (z : Coord (n+1)) := f z * power l z / mass u l
  have hi (l : Index (n+1)) : Integrable (F l) (distLaw u) :=
    (compact_int (hf.mul (Poly.mon l le_rfl)).continuous (support u)).div_const _
  have he (z : Coord (n+1)) : f z * kernel u d x z = draw x d 0 (fun l => F l z) := by
    rw [kernel,← draw_scale]
    apply draw_congr
    intro l _
    unfold F; rw [mul_div_assoc]
  unfold pair avg
  simp_rw [he]
  rw [(integral_draw x d 0 F hi).2]
  apply draw_congr
  intro l _
  unfold F coeff pair avg
  rw [integral_div]

theorem kernel_limit (u : Shape (n+1)) (hx : Simplex x) (hf : Poly m f) :
    Tendsto (fun d => pair u f (kernel u d x)) atTop (𝓝 (f x)) := by
  induction hf with
  | mon k hk =>
    have e : coeff u (power k) = ratio u k := by
      funext l
      rw [coeff,swap,ratio,← moment u (l+k)]
      simp only [pair,← power_add]
    simp_rw [kernel_test u x _ (Poly.mon k hk),e]
    exact average_limit u x k 0 hx
  | add h k ih ik =>
    simp_rw [add_pair u h k (kernel_poly u _ x)]
    exact ih.add ik
  | scale c h ih =>
    simp_rw [scale_pair]
    exact ih.const_mul c

end FlagAreas.SimplexJacobi
