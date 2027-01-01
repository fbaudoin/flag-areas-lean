module

public import FlagAreas.Spectral.Closed

/-! The quadratic form of the multinomial kernel is a positive sum of squared moments. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet

@[expose] public noncomputable section

namespace FlagAreas.Spectral

variable {n : ℕ} {u x y : Coord n} {a t : ℝ} {d i : ℕ}
variable {Q : ℝ → ProbabilityMeasure (Coord n)} {μ : Measure (Coord n)} {s : ℝ}

theorem draw_one_nonneg {f : Index n → ℝ} (hf : ∀ k, 0 ≤ f k) (k : Index n) (d : ℕ) :
    0 ≤ draw 1 d k f := by
  induction d generalizing k with
  | zero => exact hf k
  | succ d ih =>
    rw [draw]
    exact Finset.sum_nonneg fun i _ => mul_nonneg zero_le_one (ih _)

theorem draw_one_le (k : Index n) {f : Index n → ℝ} (hf : ∀ k, 0 ≤ f k) :
    f k ≤ draw 1 (degree k) 0 f := by
  induction k using (measure degree).wf.induction generalizing f with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      simp [degree,draw]
    obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := by
      by_contra! h
      exact hk (funext h)
    have hd := degree_lower k hi
    have H := ih (lower k i) (show degree (lower k i) < degree k by omega)
      (f := fun l => f (raiseIdx l i)) (fun l => hf _)
    rw [raise_lower k i hi,draw_shift] at H
    rw [← hd,draw]
    apply H.trans
    simpa only [Pi.one_apply,one_mul] using
      Finset.single_le_sum (f := fun j => draw 1 (degree (lower k i)) (raiseIdx 0 j) f)
        (fun j _ => draw_one_nonneg hf _ _) (Finset.mem_univ i)

def coeff (μ : Measure (Coord n)) (f : Coord n → ℝ) (k : Index n) :=
  ∫ z, power k z * f z ∂μ

theorem draw_pair [IsFiniteMeasure μ] (hs : ∀ᵐ z ∂μ, Simplex z)
    {f : Coord n → ℝ} (hf : Continuous f) (g : Index n → ℝ) (d : ℕ) :
    ∫ z, draw z d 0 g * f z ∂μ = draw 1 d 0 (fun k => coeff μ f k * g k) := by
  let F (k : Index n) (z : Coord n) := power k z * f z * g k
  have he (z : Coord n) : draw z d 0 g * f z = draw 1 d 0 (fun k => F k z) := by
    simp only [F,mul_right_comm (power _ z) (f z),mul_comm _ (f z),draw_scale,draw_power]
    simp [power]
  have hi (k : Index n) : Integrable (F k) μ :=
    compact_int (by unfold F power;fun_prop) hs
  simp_rw [he]
  rw [(integral_draw 1 d 0 F hi).2]
  exact draw_congr _ _ _ _ _ fun k _ => integral_mul_const _ _

theorem kernel_pair [IsFiniteMeasure μ] (hs : ∀ᵐ z ∂μ, Simplex z)
    {f : Coord n → ℝ} (hf : Continuous f) (u x : Coord n) (d : ℕ) :
    ∫ z, kernel u d x z * f z ∂μ = draw x d 0 (fun k => coeff μ f k / mass u k) := by
  let F (k : Index n) (z : Coord n) := power k z * f z / mass u k
  have he (z : Coord n) : kernel u d x z * f z = draw x d 0 (fun k => F k z) := by
    rw [kernel,mul_comm,← draw_scale]
    exact draw_congr _ _ _ _ _ fun k _ => by unfold F;ring
  have hi (k : Index n) : Integrable (F k) μ :=
    compact_int (by unfold F power;fun_prop) hs
  simp_rw [he]
  rw [(integral_draw x d 0 F hi).2]
  exact draw_congr _ _ _ _ _ fun k _ => integral_div _ _

theorem annihilate [IsFiniteMeasure μ] (hs : ∀ᵐ z ∂μ, Simplex z)
    (hn : 0 < n) {f : Coord n → ℝ} (hf : Continuous f) (u : Coord n) (k : Index n)
    (h : ∀ x, Simplex x → ∫ z, kernel u (degree k) x z * f z ∂μ = 0) : coeff μ f k = 0 := by
  let g (l : Index n) := coeff μ f l / mass u l
  have he : draw 1 (degree k) 0 (fun l => coeff μ f l * g l) = 0 := by
    rw [← draw_pair hs hf]
    apply integral_eq_zero_of_ae
    filter_upwards [hs] with z hz
    rw [show draw z (degree k) 0 g = 0 from (kernel_pair hs hf u z _).symm.trans (h z hz),zero_mul]
    rfl
  have hp (l : Index n) : 0 ≤ coeff μ f l * g l := by
    rw [show g l = _ from rfl,← mul_div_assoc]
    exact div_nonneg (mul_self_nonneg _) (mass_pos u _ hn).le
  have H := le_antisymm ((draw_one_le k hp).trans he.le) (hp k)
  rcases mul_eq_zero.mp H with h|h
  · exact h
  exact (div_eq_zero_iff.mp h).resolve_right (mass_pos u k hn).ne'

end FlagAreas.Spectral
