module

public import FlagAreas.Spectral.Factors

/-! Degree blocks of the simplex Jacobi kernel, defined by triangular inversion. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet

@[expose] public noncomputable section

namespace FlagAreas.Spectral

variable {n : ℕ} {u x y : Coord n} {a t : ℝ} {d i : ℕ}

def block (u x y : Coord n) (i : ℕ) : ℝ :=
  (kernel u i x y - ∑ j ∈ (Finset.range i).attach,
    factor (total (params u)) i j.val * block u x y j.val) /
      factor (total (params u)) i i
termination_by i
decreasing_by exact Finset.mem_range.mp j.property

theorem block_eq (u x y : Coord n) (i : ℕ) :
    block u x y i =
      (kernel u i x y - ∑ j ∈ Finset.range i,
        factor (total (params u)) i j * block u x y j) / factor (total (params u)) i i := by
  rw [block]
  rw [Finset.sum_attach (Finset.range i) (fun j => factor (total (params u)) i j * block u x y j)]

theorem block_symm (u x y : Coord n) (i : ℕ) : block u x y i = block u y x i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [block_eq,block_eq u y x,kernel_symm]
    congr 2
    exact Finset.sum_congr rfl fun j hj => by rw [ih _ (Finset.mem_range.mp hj)]

theorem recover (u x y : Coord n) (hn : 0 < n) (d : ℕ) :
    ∑ i ∈ Finset.range (d+1), factor (total (params u)) d i * block u x y i = kernel u d x y := by
  rw [Finset.sum_range_succ,block_eq u x y d,mul_div_cancel₀ _ (factor_pos
    (one_le_total u hn) le_rfl).ne',add_sub_cancel]

theorem block_zero (u x y : Coord n) (hn : 0 < n) : block u x y 0 = 1 := by
  simpa [kernel,draw,power,mass_zero u hn] using recover u x y hn 0


theorem scaled_bound (hn : 0 < n) (hx : Simplex x) (hy : Simplex y)
    (u : Coord n) (D : ℝ) (i : ℕ) (hd : total (params u) + 2*i ≤ D) :
    factor (total (params u)) i i * |block u x y i| ≤ D^(2*i+1) := by
  let a := total (params u)
  have ha : 1 ≤ a := one_le_total u hn
  change a + 2*i ≤ D at hd
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hi := Nat.cast_nonneg (α := ℝ) i
    have hD : 1 ≤ D := by linarith
    have hD' : 0 < D := by linarith
    have hp := factor_pos ha (le_refl i)
    have H (j : ℕ) (hj : j ∈ Finset.range i) :
        |factor a i j * block u x y j| ≤ D^(2*i) := by
      have h := Finset.mem_range.mp hj
      have h' : (j:ℝ) < i := by exact_mod_cast h
      rw [abs_mul,abs_of_pos (factor_pos ha h.le)]
      calc
        _ ≤ D^(i-j) * factor a j j * |block u x y j| :=
          mul_le_mul_of_nonneg_right (factor_bound ha h.le (by linarith)) (abs_nonneg _)
        _ ≤ D^(i-j) * D^(2*j+1) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (ih j h (by linarith)) (by positivity)
        _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hD (by omega)
    have hsum : |∑ j ∈ Finset.range i, factor a i j * block u x y j| ≤ i * D^(2*i) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      simpa using Finset.sum_le_sum H
    rw [block_eq,abs_div,abs_of_pos hp,mul_div_cancel₀ _ hp.ne']
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (kernel_nonneg u x y i hn hx hy)]
    have hk : kernel u i x y ≤ D^(2*i) :=
      (kernel_bound u hn hy hx i D (by change a + i ≤ D;linarith)).trans
        (pow_le_pow_right₀ hD (by omega))
    apply (add_le_add hk hsum).trans
    rw [pow_succ',← one_add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem block_bound (hn : 0 < n) (hx : Simplex x) (hy : Simplex y)
    (u : Coord n) (D : ℝ) (i : ℕ) (hd : total (params u) + 2*i ≤ D) :
    |block u x y i| ≤ D^(3*i+1) := by
  have H := diagonal_lower (one_le_total u hn) i hd
  have hD : 0 < D := by linarith [one_le_total u hn,Nat.cast_nonneg (α := ℝ) i]
  calc
    _ ≤ D^i * factor (total (params u)) i i * |block u x y i| :=
      le_mul_of_one_le_left (abs_nonneg _) H
    _ ≤ D^i * D^(2*i+1) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (scaled_bound hn hx hy u D i hd) (by positivity)
    _ = _ := by rw [← pow_add];congr 1;omega

end FlagAreas.Spectral
