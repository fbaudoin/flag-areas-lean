module

public import FlagAreas.Simplex.Support

/-! Spectral multipliers for the finite Dirichlet polynomial kernels. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet

@[expose] public noncomputable section

namespace FlagAreas.Spectral

variable {n : ℕ} {u x y : Coord n} {a t : ℝ} {d i : ℕ}

def eigen (a : ℝ) (d : ℕ) := 2 * d * ((d:ℝ) + a - 1)

def factor (a : ℝ) (d i : ℕ) :=
  ∏ j ∈ Finset.range i, ((d:ℝ) - j) / ((d:ℝ) + a + j)

theorem loss_eq (u : Coord n) (d : ℕ) : loss u d = eigen (total (params u)) d := by
  unfold loss eigen total params
  ring

theorem one_le_total (u : Coord n) (hn : 0 < n) : 1 ≤ total (params u) :=
  le_add_of_le_of_nonneg (by exact_mod_cast hn) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem factor_succ (a : ℝ) (d i : ℕ) :
    factor a d (i+1) = factor a d i * (((d:ℝ)-i) / (d+a+i)) :=
  Finset.prod_range_succ _ _

@[simp] theorem factor_zero (a : ℝ) (d : ℕ) : factor a d 0 = 1 := by simp [factor]

theorem factor_vanish (a : ℝ) (h : d < i) : factor a d i = 0 := by
  exact Finset.prod_eq_zero (Finset.mem_range.mpr h) (by simp)

theorem factor_pos (ha : 1 ≤ a) (h : i ≤ d) : 0 < factor a d i := by
  have ha' : 0 < a := by linarith
  apply Finset.prod_pos
  intro j hj
  have hj' : (j:ℝ) < d := by exact_mod_cast (Finset.mem_range.mp hj).trans_le h
  exact div_pos (sub_pos.mpr hj') (by positivity)

theorem factor_le (ha : 1 ≤ a) (d i : ℕ) : factor a d i ≤ 1 := by
  rcases lt_or_ge d i with h|h
  · rw [factor_vanish _ h]; norm_num
  have ha' : 0 < a := by linarith
  apply Finset.prod_le_one₀
  · intro j hj
    have hj' : (j:ℝ) < d := by exact_mod_cast (Finset.mem_range.mp hj).trans_le h
    exact div_nonneg (sub_nonneg.mpr hj'.le) (by positivity)
  · intro j _
    apply (div_le_one (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) j]

theorem factor_limit (a : ℝ) (i : ℕ) : Tendsto (fun d => factor a d i) atTop (𝓝 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have H : Tendsto (fun d : ℕ => (d:ℝ) + a + i) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have K := tendsto_const_nhds (x := (1:ℝ)) |>.sub
      ((tendsto_const_nhds (x := a+2*i)).div_atTop H)
    rw [sub_zero] at K
    have E := ih.mul K
    rw [mul_one] at E
    apply E.congr'
    filter_upwards [H.eventually (eventually_gt_atTop 0)] with d hd
    change 0 < (d:ℝ)+a+i at hd
    rw [factor_succ]
    congr 1
    field_simp
    ring

theorem factor_step (ha : 1 ≤ a) (d i : ℕ) :
    eigen a (d+1) * factor a d i =
      (eigen a (d+1) - eigen a i) * factor a (d+1) i := by
  have ha' : 0 < a := by linarith
  induction i with
  | zero => simp [eigen]
  | succ i ih =>
    rw [factor_succ,factor_succ,← mul_assoc,ih]
    unfold eigen
    push_cast
    field_simp
    ring


theorem step_bound (ha : 1 ≤ a) (h : i ≤ d) :
    factor a (d+1) i ≤ ((d:ℝ)+1) * factor a d i := by
  have ha' : 0 < a := by linarith
  have E : eigen a (d+1) - eigen a i = 2 * (d+1-(i:ℝ)) * (d+a+i) := by
    unfold eigen; push_cast; ring
  have hi : (i:ℝ) ≤ d := by exact_mod_cast h
  have H : 2 * (d+a) ≤ eigen a (d+1) - eigen a i := by
    rw [E]
    calc
      _ = 2 * 1 * (d+a) := by ring
      _ ≤ _ := mul_le_mul (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) i])
        (by positivity) (by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (d+a) by positivity)
  calc
    _ ≤ (eigen a (d+1) - eigen a i) * factor a (d+1) i :=
      mul_le_mul_of_nonneg_right H (factor_pos ha (Nat.le_succ_of_le h)).le
    _ = _ := by rw [← factor_step ha];unfold eigen;push_cast;ring

theorem factor_bound (ha : 1 ≤ a) {D : ℝ} (h : i ≤ d) (hd : (d:ℝ) ≤ D) :
    factor a d i ≤ D^(d-i) * factor a i i := by
  induction d, h using Nat.le_induction with
  | base => simp
  | succ d h ih =>
    have he : (d:ℝ)+1 ≤ D := by exact_mod_cast hd
    apply (step_bound ha h).trans
    rw [Nat.succ_sub h,pow_succ',mul_assoc]
    exact mul_le_mul he (ih (by linarith)) (factor_pos ha h).le (by linarith [Nat.cast_nonneg (α := ℝ) d])

theorem diagonal_lower (ha : 1 ≤ a) (d : ℕ) {D : ℝ} (hd : a+2*d ≤ D) :
    1 ≤ D^d * factor a d d := by
  have ha' : 0 < a := by linarith
  have hd' : 0 ≤ D := by linarith [Nat.cast_nonneg (α := ℝ) d]
  unfold factor
  have E : D^d = ∏ _j ∈ Finset.range d, D := by simp
  rw [E,← Finset.prod_mul_distrib]
  apply Finset.one_le_prod₀
  intro j hj
  have H : (j:ℝ)+1 ≤ d := by exact_mod_cast Finset.mem_range.mp hj
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact le_trans (by linarith : 1 * (d + a + (j:ℝ)) ≤ D)
    (le_mul_of_one_le_right hd' (by linarith))

end FlagAreas.Spectral
