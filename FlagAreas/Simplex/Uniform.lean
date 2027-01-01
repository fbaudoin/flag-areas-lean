module

public import FlagAreas.Simplex.Bound

/-! Uniform convergence of the smoothed Jacobi densities at positive times. -/

open Filter Topology MeasureTheory Set Real
open FlagAreas.Endpoint

@[expose] public noncomputable section

namespace FlagAreas.Dirichlet

variable {n : ℕ}

variable {u x y : Coord n} {Q : ℝ → ProbabilityMeasure (Coord n)} {t : ℝ}

def cost (u : Coord n) (t : ℝ) := ∑' i, majorant (total (params u)) t i

theorem cost_nonneg (u : Coord n) (t : ℝ) : 0 ≤ cost u t :=
  tsum_nonneg fun i => majorant_nonneg (params_total u) i

theorem slope_bound (h : JacobiLaw u x Q) (hn : 0 < n) (hx : Simplex x) (hy : Simplex y)
    (ht : 0 < t) (d : ℕ) :
    |slope (loss u) (approx u Q y) d t| ≤ cost u t := by
  have H : Cascade (loss u) (approx u Q y) := fun j => approx_deriv y j h hn hy
  exact cascade_abs (H.slope_cascade (fun s hs => approx_zero y h hn hs)) (loss_bound u hn)
    (params_total u) (by simp [slope]) (slope_initial u hn h hx hy) ht d

def tailBound (c : ℝ) (d : ℕ) := c / ((d:ℝ)+1)

theorem tail_limit (c : ℝ) : Tendsto (tailBound c) atTop (𝓝 0) := by
  unfold tailBound
  simpa [div_eq_mul_inv] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c

theorem adjacent (h : JacobiLaw u x Q) (hn : 0 < n) (hx : Simplex x) (hy : Simplex y)
    (ht : 0 < t) (d : ℕ) :
    dist (approx u Q y d t) (approx u Q y (d+1) t) ≤
      tailBound (cost u t) d - tailBound (cost u t) (d+1) := by
  have H := slope_bound h hn hx hy ht (d+1)
  have hl := loss_bound u hn (d+1)
  have hl' : 0 < loss u (d+1) := lt_of_lt_of_le (by positivity) hl
  rw [slope,Nat.add_sub_cancel,abs_mul,abs_of_pos hl'] at H
  rw [Real.dist_eq]
  apply le_trans ((le_div_iff₀' hl').mpr H)
  unfold tailBound
  have he (c : ℝ) : c / ((d:ℝ)+1) - c / (↑(d+1)+1) =
      c / (((d:ℝ)+1)*((d:ℝ)+1+1)) := by push_cast; field_simp; ring
  rw [he]
  apply div_le_div_of_nonneg_left (cost_nonneg u t) (by positivity)
  push_cast at hl
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

theorem tail_estimate (h : JacobiLaw u x Q) (hn : 0 < n) (hx : Simplex x) (hy : Simplex y)
    (ht : 0 < t) (d m : ℕ) (hd : d ≤ m) :
    dist (approx u Q y d t) (approx u Q y m t) ≤ tailBound (cost u t) d := by
  have he : dist (approx u Q y d t) (approx u Q y m t) ≤
      tailBound (cost u t) d - tailBound (cost u t) m := by
    induction m,hd using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      apply le_trans (dist_triangle _ (approx u Q y m t) _)
      linarith [adjacent h hn hx hy ht m]
  exact he.trans (sub_le_self _ (div_nonneg (cost_nonneg u t) (by positivity)))

def heat (u : Coord n) (Q : ℝ → ProbabilityMeasure (Coord n)) (t : ℝ) (y : Coord n) :=
  limUnder atTop (fun d => approx u Q y d t)

theorem tendsto_heat (h : JacobiLaw u x Q) (hn : 0 < n) (hx : Simplex x) (hy : Simplex y)
    (ht : 0 < t) : Tendsto (fun d => approx u Q y d t) atTop (𝓝 (heat u Q t y)) := by
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_tendsto_0' _ (tail_estimate h hn hx hy ht) (tail_limit _)))

theorem heat_error (h : JacobiLaw u x Q) (hn : 0 < n) (hx : Simplex x) (hy : Simplex y)
    (ht : 0 < t) (d : ℕ) :
    dist (heat u Q t y) (approx u Q y d t) ≤ tailBound (cost u t) d := by
  rw [dist_comm]
  exact le_of_tendsto (tendsto_const_nhds.dist (tendsto_heat h hn hx hy ht))
    ((eventually_ge_atTop d).mono fun m hm => tail_estimate h hn hx hy ht d m hm)

theorem uniform_heat (h : JacobiLaw u x Q) (hn : 0 < n) (hx : Simplex x) (ht : 0 < t) :
    TendstoUniformlyOn (smoothLaw u (Q t)) (heat u Q t) atTop {y | Simplex y} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tail_limit (cost u t)).eventually (gt_mem_nhds hε)] with d hd
  intro z hz
  rw [← approx_eq z d h ht.le]
  exact (heat_error h hn hx hz ht d).trans_lt hd

theorem heat_cont (h : JacobiLaw u x Q) (hn : 0 < n) (hx : Simplex x) (ht : 0 < t) :
    ContinuousOn (heat u Q t) {y | Simplex y} :=
  (uniform_heat h hn hx ht).continuousOn (.of_forall fun d =>
    (smooth_cont u d (h.support t ht.le)).continuousOn)

end FlagAreas.Dirichlet
