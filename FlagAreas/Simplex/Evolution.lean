module

public import FlagAreas.Simplex.Kernel

/-! The finite smoothing kernels satisfy a scalar pure-death recurrence. -/

open Filter Topology MeasureTheory Set Real
open FlagAreas.Endpoint

@[expose] public noncomputable section

namespace FlagAreas.Dirichlet

variable {n : ℕ}

variable {u x : Coord n} {Q : ℝ → ProbabilityMeasure (Coord n)}

def coeff (u : Coord n) (Q : ℝ → ProbabilityMeasure (Coord n)) (k : Index n) (s : ℝ) :=
  (∫ z, power k z ∂(Q s : Measure (Coord n))) / mass u k

def down (f : Index n → ℝ) (k : Index n) := ∑ i, k i * f (lower k i)

def velocity (u : Coord n) (f : Index n → ℝ) (k : Index n) :=
  2 * (total (shifted u k)-1) * down f k - loss u (degree k) * f k

theorem coeff_deriv (h : JacobiLaw u x Q) (hn : 0 < n) (k : Index n) (s : ℝ) (hs : 0 ≤ s) :
    HasDerivWithinAt (coeff u Q k) (velocity u (fun l => coeff u Q l s) k) (Ici 0) s := by
  have H := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s (h.recurrence.system k s hs)
  have he (l : Index n) :
      (moments Q l s).re = coeff u Q l s * mass u l := by
    rw [coeff,div_mul_cancel₀ _ (mass_pos u l hn).ne']
    rfl
  change HasDerivWithinAt (fun t => ∫ z, power k z ∂(Q t : Measure (Coord n)))
    (rhs u 0 (moments Q) k s).re (Ici 0) s at H
  convert H.div_const (mass u k) using 1
  · rfl
  rw [eq_div_iff (mass_pos u k hn).ne']
  have hb (i : Fin n) : coeff u Q (lower k i) s * mass u (lower k i) * gain u k i =
      2 * (total (shifted u k)-1) * (k i * coeff u Q (lower k i) s) * mass u k := by
    rw [mul_assoc,mul_comm (mass _ _) (gain _ _ _),balance]
    ring
  simp only [rhs,zero_add,Complex.sub_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,he,hb,velocity,down,← Finset.sum_mul,← Finset.mul_sum]
  ring

variable (y : Coord n) (d : ℕ)

theorem draw_down (hy : Simplex y) (f : Index n → ℝ) :
    draw y (d+1) 0 (down f) = ((d:ℝ)+1) * draw y d 0 f := by
  unfold down
  rw [draw_sum y (d+1) 0 Finset.univ (fun i l => l i * f (lower l i))]
  simp_rw [draw_lower]
  rw [← Finset.sum_mul,← Finset.mul_sum,hy.2,mul_one]

theorem draw_velocity (hy : Simplex y) (f : Index n → ℝ) :
    draw y (d+1) 0 (velocity u f) =
      loss u (d+1) * (draw y d 0 f - draw y (d+1) 0 f) := by
  let c := 2 * (total (params u) + ↑(d+1) - 1)
  have he : draw y (d+1) 0 (velocity u f) =
      draw y (d+1) 0 (fun k => c * down f k + (-loss u (d+1)) * f k) := by
    apply draw_congr
    intro k hk
    simp [degree] at hk
    change degree k = d+1 at hk
    rw [velocity,shift_total,hk,neg_mul,← sub_eq_add_neg]
  rw [he,draw_add,draw_scale,draw_scale,draw_down y d hy,loss_total]
  unfold c
  push_cast
  ring

theorem draw_deriv (k : Index n) {F : Index n → ℝ → ℝ} {g : Index n → ℝ}
    {s : ℝ} (h : ∀ l, HasDerivWithinAt (F l) (g l) (Ici 0) s) :
    HasDerivWithinAt (fun t => draw y d k (fun l => F l t)) (draw y d k g) (Ici 0) s := by
  induction d generalizing k with
  | zero => exact h k
  | succ d ih =>
    simp only [draw]
    exact HasDerivWithinAt.fun_sum fun i _ => (ih _).const_mul _

def approx (u : Coord n) (Q : ℝ → ProbabilityMeasure (Coord n)) (y : Coord n)
    (d : ℕ) (s : ℝ) := draw y d 0 (fun l => coeff u Q l s)

theorem approx_deriv (h : JacobiLaw u x Q) (hn : 0 < n) (hy : Simplex y)
    (s : ℝ) (hs : 0 ≤ s) :
    HasDerivWithinAt (approx u Q y (d+1))
      (loss u (d+1) * (approx u Q y d s - approx u Q y (d+1) s)) (Ici 0) s := by
  have H := draw_deriv y (d+1) 0 (fun k => coeff_deriv h hn k s hs)
  rw [draw_velocity y d hy] at H
  exact H


theorem approx_eq (h : JacobiLaw u x Q) {s : ℝ} (hs : 0 ≤ s) :
    approx u Q y d s = smoothLaw u (Q s) d y :=
  (smooth_draw u y d (h.support s hs)).symm

theorem approx_zero (_h : JacobiLaw u x Q) (hn : 0 < n) {s : ℝ} (_hs : 0 ≤ s) :
    approx u Q y 0 s = 1 := by
  rw [approx,draw,coeff,mass_zero u hn]
  simp [power]

theorem approx_initial (h : JacobiLaw u x Q) :
    approx u Q y d 0 = kernel u d y x := by
  apply draw_congr
  intro l _
  have E := h.recurrence.start l
  simp only [moments,Complex.ofReal_inj] at E
  rw [coeff,E]

theorem approx_nonneg (h : JacobiLaw u x Q) (hn : 0 < n) (hy : Simplex y)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ approx u Q y d s := by
  rw [approx_eq y d h hs,smoothLaw]
  exact integral_nonneg_of_ae ((h.support s hs).mono fun z hz => kernel_nonneg u y z d hn hy hz)

end FlagAreas.Dirichlet
