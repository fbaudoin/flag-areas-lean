module

public import FlagAreas.Simplex.Beta

/-! Unnormalized beta integration and shifts of the two exponents. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet

@[expose] public noncomputable section

namespace FlagAreas.Jacobi

variable {a b z w : ℝ} {m k d : ℕ} {f g : ℝ → ℝ}

def density (a b z : ℝ) := z ^ (a-1) * (1-z) ^ (b-1)

def pair (a b : ℝ) (f : ℝ → ℝ) :=
  ∫ z in Ioo (0:ℝ) 1, density a b z * f z

theorem pair_int (ha : 0 < a) (hb : 0 < b) (hf : Continuous f) :
    Integrable (fun z => density a b z * f z) (volume.restrict (Ioo (0:ℝ) 1)) := by
  have hi : Integrable (density a b) (volume.restrict (Ioo (0:ℝ) 1)) :=
    .of_integral_ne_zero ((beta_real a b ha hb).trans_ne (beta_pos ha hb).ne')
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact hi.mul_bdd hf.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioo).mono
    fun _ hz => hC _ ⟨hz.1.le,hz.2.le⟩)

theorem pair_const (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    pair a b (fun _ => c) = beta a b * c := by
  rw [pair,integral_mul_const]
  exact congrArg (· * c) (beta_real a b ha hb)

theorem pair_scale (a b c : ℝ) (f : ℝ → ℝ) :
    pair a b (fun z => c * f z) = c * pair a b f := by
  unfold pair
  simp_rw [mul_left_comm _ c,integral_const_mul]

theorem pair_add (ha : 0 < a) (hb : 0 < b) (hf : Continuous f) (hg : Continuous g) :
    pair a b (fun z => f z + g z) = pair a b f + pair a b g := by
  unfold pair
  simp_rw [mul_add]
  exact integral_add (pair_int ha hb hf) (pair_int ha hb hg)

theorem pair_sub (ha : 0 < a) (hb : 0 < b) (hf : Continuous f) (hg : Continuous g) :
    pair a b (fun z => f z - g z) = pair a b f - pair a b g := by
  unfold pair
  simp_rw [mul_sub]
  exact integral_sub (pair_int ha hb hf) (pair_int ha hb hg)

theorem shift_left (a b : ℝ) (f : ℝ → ℝ) :
    pair a b (fun z => z * f z) = pair (a+1) b f := by
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  unfold density
  rw [show a+1-1 = a-1+1 by ring,Real.rpow_add hz.1,Real.rpow_one]
  ring

theorem shift_right (a b : ℝ) (f : ℝ → ℝ) (m : ℕ) :
    pair a b (fun z => (1-z)^m * f z) = pair a (b+m) f := by
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  unfold density
  rw [show b+m-1 = b-1+m by ring,Real.rpow_add (sub_pos.mpr hz.2),Real.rpow_natCast]
  ring

def rising (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | m+1 => x * rising (x+1) m

theorem rising_pos (ha : 0 < a) (m : ℕ) : 0 < rising a m := by
  induction m generalizing a with
  | zero => exact zero_lt_one
  | succ m ih => exact mul_pos ha (ih (by positivity))

theorem rising_end (a : ℝ) (m : ℕ) : rising a (m+1) = (a+m) * rising a m := by
  induction m generalizing a with
  | zero => simp [rising]
  | succ m ih =>
    rw [rising,ih,rising]
    push_cast
    ring

theorem rising_diff (a : ℝ) (m : ℕ) :
    rising (a+1) (m+1) - rising a (m+1) = (m+1:ℝ) * rising (a+1) m := by
  rw [rising_end,rising]
  ring

theorem beta_step (ha : 0 < a) (hb : 0 < b) : beta (a+1) b = beta a b * a / (a+b) := by
  unfold beta
  rw [show a+1+b = a+b+1 by ring,Real.Gamma_add_one ha.ne',
    Real.Gamma_add_one (add_pos ha hb).ne']
  rw [div_mul_eq_div_div]
  ring

theorem beta_moment (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    pair a b (fun z => z^k) = beta a b * rising a k / rising (a+b) k := by
  induction k generalizing a with
  | zero => simp [rising,pair_const ha hb]
  | succ k ih =>
    simp_rw [pow_succ']
    rw [shift_left,ih (by positivity),beta_step ha hb,rising,rising,
      show a+1+b = a+b+1 by ring]
    rw [div_mul_eq_div_div]
    ring

end FlagAreas.Jacobi
