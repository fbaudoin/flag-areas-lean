module

public import FlagAreas.Construction.Drift

/-! A one-step second moment bound for squared distances controls fourth moments
when the innovation set is fixed, finite and uniform. -/

open Filter Topology
open scoped BigOperators

@[expose] public noncomputable section

namespace FlagAreas.Construction

variable {S D E : Type*} [Fintype D] [Nonempty D] [MetricSpace E]

def cost (e : S → E) (x y : S) := dist (e x) (e y) ^ 2

theorem cost_increment (e : S → E) (x y z : S) :
    (cost e x z - cost e x y)^2 ≤
      (8 * cost e x y + 2 * cost e y z) * cost e y z := by
  let a := dist (e x) (e z)
  let b := dist (e x) (e y)
  let c := dist (e y) (e z)
  have he : |a - b| ≤ c := by
    unfold a b c
    rw [abs_le]
    constructor <;> linarith [dist_triangle (e x) (e y) (e z),
      dist_triangle (e x) (e z) (e y), dist_comm (e y) (e z)]
  have hab : 0 ≤ a + b := add_nonneg dist_nonneg dist_nonneg
  have ha : a + b ≤ 2*b + c := by linarith [(abs_le.mp he).2]
  change (a^2 - b^2)^2 ≤ (8*b^2 + 2*c^2)*c^2
  rw [sq_sub_sq, mul_pow]
  apply mul_le_mul _ _ (sq_nonneg _) (by positivity)
  · exact (pow_le_pow_left₀ hab ha 2).trans (by nlinarith [sq_nonneg (2*b-c)])
  · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2

omit [Nonempty D] in
theorem finite_jump_bound {e : S → E} {J : S → D → S} {A δ : ℝ}
    (h : ∀ x y, (𝔼 d, cost e x (J y d)) - cost e x y ≤ A * δ)
    (y : S) (d : D) : cost e y (J y d) ≤ Fintype.card D * (A * δ) := by
  have he := h y y
  rw [show cost e y y = 0 by simp [cost], sub_zero] at he
  apply le_trans _ (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  rw [Fintype.card_mul_expect]
  exact Finset.single_le_sum (f := fun b => cost e y (J y b))
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem distance_bounds {e : S → E} {J : S → D → S} {A δ ε : ℝ}
    (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (h : ∀ x y, (𝔼 d, cost e x (J y d)) - cost e x y ≤ A * δ)
    (hs : 2 * Fintype.card D * A^2 * δ ≤ ε) :
    Walk.Bounds J (cost e) (10*A) δ ε := by
  refine ⟨fun x => by simp [cost], by positivity, hδ, fun x y => ?_, fun x y => ?_⟩
  · exact (h x y).trans (mul_le_mul_of_nonneg_right (by linarith) hδ)
  let a := cost e x y
  let B := 8*a + 2 * (Fintype.card D * (A * δ))
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ B := by unfold B; positivity
  have H (d : D) : cost e x (J y d)^2 ≤
      2*a * cost e x (J y d) - a^2 + B * cost e y (J y d) := by
    have hu := (cost_increment e x y (J y d)).trans (mul_le_mul_of_nonneg_right
      (show 8 * cost e x y + 2 * cost e y (J y d) ≤ B from
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (finite_jump_bound h y d) (by norm_num)))
      (sq_nonneg _))
    change (cost e x (J y d) - a)^2 ≤ _ at hu
    linarith
  have he := Finset.expect_le_expect (s := Finset.univ) (fun d _ => H d)
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, Fintype.expect_const,
    ← Finset.mul_expect, ← Finset.mul_expect] at he
  have hy := h y y
  rw [show cost e y y = 0 by simp [cost], sub_zero] at hy
  have h₁ := mul_le_mul_of_nonneg_left (h x y) (show 0 ≤ 2*a by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hy hb
  have h₃ := mul_le_mul_of_nonneg_right hs hδ
  unfold B a at *
  linarith

theorem distance_control [MetricSpace S] {e : S → E} (hc : Continuous e)
    (hd : ∀ x y, dist x y ≤ dist (e x) (e y))
    {J : ℕ → S → D → S} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ᶠ k in atTop, ∀ x y, (𝔼 d, cost e x (J k y d)) - cost e x y ≤ A * mesh k) :
    Control J (cost e) (10*A) := by
  refine ⟨((hc.comp continuous_fst).dist (hc.comp continuous_snd)).pow 2,
    fun x y => pow_le_pow_left₀ dist_nonneg (hd x y) 2, fun ε hε => ?_⟩
  have ht := mesh_zero.const_mul (2 * Fintype.card D * A^2)
  rw [mul_zero] at ht
  filter_upwards [h, ht.eventually (gt_mem_nhds hε)] with k hk he
  exact distance_bounds hA (mesh_pos k).le hk he.le

end FlagAreas.Construction
