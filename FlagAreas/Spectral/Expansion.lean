module

public import FlagAreas.Spectral.Evolution
public import Mathlib.Analysis.Normed.Group.Tannery

/-! Locally uniform, absolutely convergent Jacobi expansion by degree. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet

@[expose] public noncomputable section

namespace FlagAreas.Spectral

variable {n : ℕ} {u x y : Coord n} {a t : ℝ} {d i : ℕ}

def bound (A T : ℝ) (i : ℕ) := majorant A (T/16) (3*i+1)

theorem summable_bound {A T : ℝ} (ha : 0 ≤ A) (ht : 0 < T) :
    Summable (bound A T) :=
  (majorant_summable ha (show 0 < T/16 by positivity)).comp_injective
    (i := fun i : ℕ => 3*i+1) (by intro i j h;dsimp at h;omega)

theorem term_bound {A T : ℝ} (hn : 0 < n) (hx : Simplex x) (hy : Simplex y)
    (ha : total (params u) ≤ A) (hT : 0 < T) (h1 : T ≤ 1) (ht : T ≤ t) (i : ℕ) :
    ‖term u x y i t‖ ≤ bound A T i := by
  let j := 3*i+1
  have ha' := (params_total u).trans ha
  rw [Real.norm_eq_abs, term, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul _ (Real.exp_le_exp.mpr _) (Real.exp_pos _).le (growth_nonneg ha' _)
  · apply (block_bound hn hx hy u (A+(j:ℝ)+4) i (by dsimp [j];push_cast;linarith)).trans
    exact pow_le_pow_right₀ (by linarith : 1 ≤ A+(j:ℝ)+4) (Nat.le_add_right j 4)
  · change -loss u i * t ≤ (j:ℝ)^2 * (2/((j:ℝ)+1) - T/16)
    have h := mul_le_mul (loss_bound u hn i) ht hT.le
      ((by positivity : 0 ≤ 2*(i:ℝ)^2).trans (loss_bound u hn i))
    by_cases hi : i = 0
    · subst i
      norm_num [j] at h ⊢
      linarith
    have hi' : (1:ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
    have hj : (j:ℝ)^2 ≤ 16*(i:ℝ)^2 := by
      convert pow_le_pow_left₀ (Nat.cast_nonneg j)
        (show (j:ℝ) ≤ 4*i by dsimp [j];push_cast;linarith) 2 using 1
      ring
    have hp : 0 ≤ (j:ℝ)^2 * (2/((j:ℝ)+1)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hj hT.le,show 0 ≤ (i:ℝ)^2*T by positivity]

def transition (u x y : Coord n) (t : ℝ) := ∑' i, term u x y i t

theorem transition_symm (u x y : Coord n) (t : ℝ) :
    transition u x y t = transition u y x t := by
  unfold transition
  exact tsum_congr fun i => by rw [term,term,block_symm]

theorem term_summable (u : Coord n) (hn : 0 < n) (hx : Simplex x) (hy : Simplex y)
    (ht : 0 < t) : Summable (fun i => term u x y i t) :=
  .of_norm_bounded (summable_bound (params_total u) (lt_min ht zero_lt_one))
    (term_bound hn hx hy le_rfl (lt_min ht zero_lt_one) (min_le_right _ _) (min_le_left _ _))

theorem finite_limit (u : Coord n) (hn : 0 < n) (hx : Simplex x) (hy : Simplex y)
    (ht : 0 < t) : Tendsto (fun d => finite u x y d t) atTop (𝓝 (transition u x y t)) := by
  let a := total (params u)
  let f (d i : ℕ) := factor a d i * term u x y i t
  have he (d : ℕ) : finite u x y d t = ∑' i, f d i := by
    refine (tsum_eq_sum (s := Finset.range (d+1)) ?_).symm
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [factor_vanish _ (show d < i by omega),zero_mul]
  simp_rw [he]
  refine tendsto_tsum_of_dominated_convergence (f := f) (term_summable u hn hx hy ht).norm ?_ ?_
  · intro i
    simpa [f] using (factor_limit a i).mul_const (term u x y i t)
  filter_upwards with d i
  unfold f
  rw [norm_mul]
  have h : 0 ≤ factor a d i := by
    rcases le_or_gt i d with hi|hi
    · exact (factor_pos (one_le_total u hn) hi).le
    rw [factor_vanish _ hi]
  rw [Real.norm_eq_abs, abs_of_nonneg h]
  exact mul_le_of_le_one_left (norm_nonneg _) (factor_le (one_le_total u hn) d i)

theorem expansion {Q : ℝ → ProbabilityMeasure (Coord n)} (h : JacobiLaw u x Q)
    (hn : 0 < n) (hx : Simplex x) (hy : Simplex y) (ht : 0 < t) :
    q u Q t y = transition u x y t := by
  rw [q_eq _ _ _ hy]
  exact tendsto_nhds_unique (tendsto_heat h hn hx hy ht)
    ((finite_limit u hn hx hy ht).congr (fun d => finite_eq h hn hy d ht.le))

end FlagAreas.Spectral
