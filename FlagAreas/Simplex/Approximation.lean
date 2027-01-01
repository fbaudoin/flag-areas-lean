module

public import FlagAreas.Simplex.Draw

/-! A multinomial mixture of Dirichlet probabilities approximates point masses. -/

open Filter Topology MeasureTheory Set Real
open FlagAreas.Endpoint

@[expose] public noncomputable section

namespace FlagAreas.Dirichlet

variable {n : ℕ}

variable (u x : Coord n) (k l : Index n) (i : Fin n) (d : ℕ)

def ratio (u : Coord n) (k l : Index n) := mass u (l+k) / mass u l

theorem degree_add : degree (l+k) = degree l + degree k := by
  simp [degree,Finset.sum_add_distrib]

theorem ratio_raise :
    ratio u (raiseIdx k i) l = (1 + |u i| + k i + l i) /
      (total (params u) + degree l + degree k) * ratio u k l := by
  have he : l + raiseIdx k i = raiseIdx (l+k) i := by
    ext j; simp [raiseIdx,add_assoc]
  rw [ratio,he,mass_raise,shift_total,degree_add,ratio,Pi.add_apply]
  push_cast
  rw [← add_assoc (total (params u))]
  ring

def average (u x : Coord n) (k l : Index n) (d : ℕ) :=
  draw x d l (ratio u k)

theorem average_raise :
    let b := total (params u) + degree l + degree k
    let a := 1 + |u i| + k i + l i
    average u x (raiseIdx k i) l (d+1) =
      a / (b+(d+1)) * average u x k l (d+1) +
        (1 - b / (b+(d+1))) * x i * average u x k (raiseIdx l i) d := by
  intro b a
  let c : ℝ := b+(d+1)
  have hc : c ≠ 0 := by
    have := total_pos (Fin.pos i) (v := params u) (fun j => abs_nonneg _)
    unfold c b
    positivity
  have he : draw x (d+1) l (ratio u (raiseIdx k i)) =
      draw x (d+1) l (fun r => ((1+|u i|+k i)/c) * ratio u k r +
        (1/c) * (r i * ratio u k r)) := by
    apply draw_congr
    intro r hr
    rw [ratio_raise,hr]
    push_cast
    rw [show total (params u) + ((degree l:ℝ) + (d+1)) + degree k = c by unfold c b; ring]
    ring
  unfold average
  rw [he,draw_add,draw_scale,draw_scale,draw_count x d l (ratio u k) i]
  change _ = a / c * _ + (1 - b / c) * _ * _
  field_simp
  unfold a c
  ring

theorem average_limit (hn : 0 < n) (hx : Simplex x) :
    Tendsto (average u x k l) atTop (𝓝 (power k x)) := by
  induction k using (measure degree).wf.induction generalizing l with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      have he : ratio u 0 = fun _ => 1 := by
        ext r; rw [ratio,add_zero,div_self (mass_pos u r hn).ne']
      have h : average u x 0 l = fun _ => 1 := by funext d; rw [average,he,draw_const _ _ _ hx]
      rw [h]; simp [power]
    obtain ⟨j,hj⟩ : ∃ j, k j ≠ 0 := by
      by_contra! h
      exact hk (funext h)
    let r := lower k j
    have H := ih r (lower_degree hj)
    let b := total (params u) + degree l + degree r
    let a := 1 + |u j| + r j + l j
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


theorem power_bound (hx : Simplex x) : power k x ∈ Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun i _ => pow_nonneg (hx.1 i).1 _),
    Finset.prod_le_one₀ (fun i _ => pow_nonneg (hx.1 i).1 _)
      (fun i _ => pow_le_one₀ (hx.1 i).1 (hx.1 i).2)⟩

theorem power_add : power (l+k) x = power l x * power k x := by
  simp [power,pow_add,Finset.prod_mul_distrib]

theorem ratio_bound (hn : 0 < n) : ratio u k l ∈ Icc (0:ℝ) 1 := by
  obtain ⟨μ,_,h⟩ := reference_exists hn
  have := h.probability u hn
  refine ⟨(div_pos (mass_pos u _ hn) (mass_pos u _ hn)).le,
    (div_le_one (mass_pos u l hn)).mpr ?_⟩
  rw [← h.moment u _ hn,← h.moment u _ hn]
  apply integral_mono_ae
  · exact .of_integral_ne_zero ((h.moment u _ hn).trans_ne (mass_pos u _ hn).ne')
  · exact .of_integral_ne_zero ((h.moment u _ hn).trans_ne (mass_pos u _ hn).ne')
  filter_upwards [h.law_inside u] with y hy
  rw [power_add]
  exact mul_le_of_le_one_right (power_bound y l hy.simplex).1 (power_bound y k hy.simplex).2

theorem average_bound (hn : 0 < n) (hx : Simplex x) : average u x k l d ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact (draw_zero x d l).ge.trans
      (draw_mono x d l _ _ hx (fun r _ => (ratio_bound u k r hn).1))
  · exact (draw_mono x d l _ (fun _ => 1) hx
      (fun r _ => (ratio_bound u k r hn).2)).trans_eq (draw_const x d l hx 1)

end FlagAreas.Dirichlet
