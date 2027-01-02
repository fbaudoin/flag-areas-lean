module

public import FlagAreas.SimplexJacobi.Eigen

/-! Multinomial approximation of the identity for all Dirichlet shapes. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {u : Shape (n+1)} {x y : Coord (n+1)}


variable (u : Shape (n+1)) (x : Coord (n+1)) (k l : Index (n+1)) (i : Fin (n+1)) (d : ℕ)

def ratio (u : Shape n) (k l : Index n) := mass u (l+k) / mass u l

theorem ratio_raise :
    ratio u (raiseIdx k i) l = ((u i).val + k i + l i) /
      (sum u + degree l + degree k) * ratio u k l := by
  have he : l + raiseIdx k i = raiseIdx (l+k) i := by
    ext j; simp [raiseIdx,add_assoc]
  rw [ratio,he,mass_raise,degree_add,ratio,Pi.add_apply]
  push_cast
  rw [← add_assoc (sum u)]
  ring

def average (u : Shape n) (x : Coord n) (k l : Index n) (d : ℕ) :=
  draw x d l (ratio u k)

theorem average_raise :
    let b := sum u + degree l + degree k
    let a := (u i).val + k i + l i
    average u x (raiseIdx k i) l (d+1) =
      a / (b+(d+1)) * average u x k l (d+1) +
        (1 - b / (b+(d+1))) * x i * average u x k (raiseIdx l i) d := by
  intro b a
  let c : ℝ := b+(d+1)
  have hc : c ≠ 0 := by
    have := sum_pos u
    unfold c b
    positivity
  have he : draw x (d+1) l (ratio u (raiseIdx k i)) =
      draw x (d+1) l (fun r => (((u i).val+k i)/c) * ratio u k r +
        (1/c) * (r i * ratio u k r)) := by
    apply draw_congr
    intro r hr
    rw [ratio_raise,hr]
    push_cast
    rw [show sum u + ((degree l:ℝ) + (d+1)) + degree k = c by unfold c b; ring]
    ring
  unfold average
  rw [he,draw_add,draw_scale,draw_scale,draw_count x d l (ratio u k) i]
  change _ = a / c * _ + (1 - b / c) * _ * _
  field_simp
  unfold a c
  ring

theorem average_limit (hx : Simplex x) :
    Tendsto (average u x k l) atTop (𝓝 (power k x)) := by
  induction k using (measure degree).wf.induction generalizing l with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      have he : ratio u 0 = fun _ => 1 := by
        ext r; rw [ratio,add_zero,div_self (mass_pos u r).ne']
      have h : average u x 0 l = fun _ => 1 := by funext d; rw [average,he,draw_const _ _ _ hx]
      rw [h]; simp [power]
    obtain ⟨j,hj⟩ : ∃ j, k j ≠ 0 := by
      by_contra! h
      exact hk (funext h)
    let r := lower k j
    have H := ih r (lower_degree hj)
    let b := sum u + degree l + degree r
    let a := (u j).val + r j + l j
    have hd : Tendsto (fun m : ℕ => b + (m+1 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hc (z : ℝ) : Tendsto (fun m : ℕ => z / (b + (m+1 : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hd
    have E := ((hc a).mul ((H l).comp (tendsto_add_atTop_nat 1))).add
      (((tendsto_const_nhds (x := (1:ℝ))).sub (hc b)).mul_const (x j) |>.mul (H (raiseIdx l j)))
    rw [← raise_lower k j hj,power_raise,← tendsto_add_atTop_iff_nat 1]
    simp only [average_raise]
    rw [mul_comm (power _ _) (x j)]
    simpa only [a,b,r,Function.comp_def,zero_mul,zero_add,sub_zero,one_mul] using E

end FlagAreas.SimplexJacobi
