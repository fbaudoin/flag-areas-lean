module

public import FlagAreas.Simplex.Cascade

/-! A summable majorant for the pure-death equations at positive times. -/

open Filter Topology MeasureTheory Set Real
open FlagAreas.Endpoint

@[expose] public noncomputable section

namespace FlagAreas.Dirichlet

variable {n : ℕ}

def growth (T : ℝ) (i : ℕ) := (T+i+4)^(i+4)

def majorant (T t : ℝ) (i : ℕ) :=
  growth T i * Real.exp ((i:ℝ)^2 * (2/((i:ℝ)+1) - t))

variable {T t : ℝ}

theorem growth_nonneg (hT : 0 ≤ T) (i : ℕ) : 0 ≤ growth T i := by
  unfold growth; positivity

theorem majorant_nonneg (hT : 0 ≤ T) (i : ℕ) : 0 ≤ majorant T t i :=
  mul_nonneg (growth_nonneg hT i) (Real.exp_pos _).le

theorem majorant_summable (hT : 0 ≤ T) (ht : 0 < t) : Summable (majorant T t) := by
  have hh : Tendsto (fun i : ℕ => T+i+4) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  apply Real.summable_exp_neg_nat.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hh.eventually (Real.isLittleO_log_id_atTop.bound (by positivity : 0 < t/16)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (T+4)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (6/t))] with i hl hi hj
  change T+4 ≤ (i:ℝ) at hi
  change 6/t ≤ (i:ℝ) at hj
  have h : 0 < T+i+4 := by positivity
  have hlog : Real.log (T+i+4) ≤ t/16 * (T+i+4) := by
    simp only [id,Real.norm_eq_abs,abs_of_pos h] at hl
    exact (le_abs_self _).trans hl
  have h₁ : ((i:ℝ)+4) * Real.log (T+i+4) ≤ t/4 * i^2 := by
    calc
      _ ≤ ((i:ℝ)+4) * (t/16 * (T+i+4)) := by gcongr
      _ ≤ (2*i) * (t/16 * (2*i)) := by gcongr <;> linarith
      _ = _ := by ring
  have h₂ : (i:ℝ)^2 * (2/((i:ℝ)+1)) ≤ 2*i := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) i])
  have h₃ := mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mp hj) (Nat.cast_nonneg (α := ℝ) i)
  rw [Real.norm_of_nonneg (majorant_nonneg hT i),majorant,growth,
    ← Real.exp_log (pow_pos h (i+4)),Real.log_pow,← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith

theorem envelope_bound (hT : 0 ≤ T) (ht : 0 < t) (d : ℕ) :
    envelope (growth T) d t ≤ ∑' i, majorant T t i := by
  refine le_trans (Finset.sum_le_sum (g := majorant T t) ?_)
    ((majorant_summable hT ht).sum_le_tsum _ (fun i _ => majorant_nonneg hT i))
  intro i _
  unfold term majorant
  apply mul_le_mul_of_nonneg_left _ (growth_nonneg hT _)
  apply Real.exp_le_exp.mpr
  gcongr
  exact sub_le_self _ (by positivity)

theorem cascade_abs {L : ℕ → ℝ} {F : ℕ → ℝ → ℝ} (h : Cascade L F)
    (hL : ∀ i : ℕ, 2 * (i:ℝ)^2 ≤ L i) (hT : 0 ≤ T)
    (h₀ : ∀ s, 0 ≤ s → F 0 s = 0) (hi : ∀ i, |F i 0| ≤ growth T i)
    (ht : 0 < t) (d : ℕ) : |F d t| ≤ ∑' i, majorant T t i := by
  apply le_trans _ (envelope_bound hT ht d)
  rw [abs_le]
  exact ⟨neg_le.mp (h.neg.upper _ hL (growth_nonneg hT) (fun s hs => by simp [h₀ s hs])
    (fun i => (neg_le_abs _).trans (hi i)) d t ht.le),
    h.upper _ hL (growth_nonneg hT) h₀ (fun i => (le_abs_self _).trans (hi i)) d t ht.le⟩


variable (u : Coord n) (hn : 0 < n)

theorem params_total : 0 ≤ total (params u) :=
  add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

include hn in
theorem mass_lower (k : Index n) (D : ℝ) (hD : total (params u) + degree k ≤ D) :
    1 ≤ D ^ degree k * mass u k := by
  induction k using (measure degree).wf.induction with
  | h k ih =>
    by_cases hk : k = 0
    · subst k; simp [degree,mass_zero u hn]
    obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := by
      by_contra! h
      exact hk (funext h)
    let l := lower k i
    have hh : k = raiseIdx l i := (raise_lower k i hi).symm
    rw [hh,degree_raise,Nat.cast_add,Nat.cast_one] at hD
    have hp := shift_total_pos u l i
    rw [shift_total] at hp
    have hd : 0 ≤ D := by linarith
    have hl := ih l (lower_degree hi) (by linarith)
    rw [hh,degree_raise,pow_succ,mass_raise,shift_total]
    apply hl.trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hd _)
    rw [← mul_div_assoc,le_div_iff₀ hp]
    have hm := mass_pos u l hn
    calc
      _ ≤ mass u l * D := by gcongr; linarith
      _ ≤ mass u l * D * (1 + |u i| + l i) :=
        le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg (u i), Nat.cast_nonneg (α := ℝ) (l i)])
      _ = _ := by ring

include hn in
theorem kernel_bound {x y : Coord n} (hx : Simplex x) (hy : Simplex y) (d : ℕ)
    (D : ℝ) (hD : total (params u) + d ≤ D) :
    kernel u d y x ≤ D^d := by
  apply le_trans _ (draw_const y d 0 hy (D^d)).le
  apply draw_mono _ _ _ _ _ hy
  intro l hl
  have he : degree l = d := by simpa [degree] using hl
  rw [div_le_iff₀ (mass_pos u l hn),← he]
  exact (power_bound x l hx).2.trans (mass_lower u hn l D (by rwa [he]))

include hn in
theorem slope_initial {x y : Coord n} {Q : ℝ → ProbabilityMeasure (Coord n)}
    (h : JacobiLaw u x Q) (hx : Simplex x) (hy : Simplex y) (d : ℕ) :
    |slope (loss u) (approx u Q y) d 0| ≤ growth (total (params u)) d := by
  let D := total (params u) + d + 4
  have ht := params_total u
  have hd : 4 ≤ D := by unfold D; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hb (m : ℕ) (hm : m ≤ d) : kernel u m y x ≤ D^d :=
    (kernel_bound u hn hx hy m D (by unfold D; linarith [show (m:ℝ) ≤ d by exact_mod_cast hm])).trans
      (pow_le_pow_right₀ (by linarith) hm)
  rw [slope,approx_initial _ _ h,approx_initial _ _ h,abs_mul,abs_of_nonneg
    (le_trans (by positivity) (loss_bound u hn d))]
  have hf : |kernel u (d-1) y x - kernel u d y x| ≤ D^d := by
    rw [abs_le]
    constructor <;> linarith [kernel_nonneg u y x (d-1) hn hy hx,kernel_nonneg u y x d hn hy hx,
      hb (d-1) (Nat.sub_le _ _),hb d le_rfl]
  have hL : loss u d ≤ D^4 := by
    rw [loss_total]
    calc
      _ ≤ 2 * D * D := by
        have hle : (d:ℝ) ≤ D := by unfold D; linarith
        have hp : total (params u) + d - 1 ≤ D := by unfold D; linarith
        exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by gcongr) (by linarith))
      _ ≤ D^4 := by nlinarith [mul_nonneg (sq_nonneg D) (show 0 ≤ D^2 - 2 by nlinarith)]
  change _ ≤ D^(d+4)
  rw [pow_add,mul_comm (D^d)]
  exact mul_le_mul hL hf (abs_nonneg _) (by positivity)

end FlagAreas.Dirichlet
