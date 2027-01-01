module

public import FlagAreas.Construction.Limit

/-! Local expansion of expected increments against bounded past tests. -/

open Filter MeasureTheory Topology
open scoped BigOperators

@[expose] public noncomputable section

namespace FlagAreas.Construction

variable {S D : Type*} [Fintype D] [Nonempty D]

def Accurate (jump : S → D → S) (F G : S → ℝ) (δ ε : ℝ) :=
  ∀ x, |(𝔼 d, F (jump x d)) - F x - δ * G x| ≤ ε * δ

def Consistent (J : ℕ → S → D → S) (F G : S → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Accurate (J n) F G (mesh n) ε

namespace Walk

variable (a : S) (jump : S → D → S) {q : S → S → ℝ} {C δ ε B : ℝ} {F G : S → ℝ}

omit [Nonempty D] in
theorem abs_E (m : ℕ) {f g : (ℕ → S) → ℝ} (h : ∀ x, |f x| ≤ g x) :
    |E a jump m f| ≤ E a jump m g := by
  rw [abs_le]
  constructor
  · rw [neg_le]
    unfold E
    rw [← Finset.expect_neg_distrib]
    exact Finset.expect_le_expect fun w _ => neg_le.mp (abs_le.mp (h _)).1
  · exact Finset.expect_le_expect fun w _ => (abs_le.mp (h _)).2

theorem drift_step (h : Bounds jump q C δ ε) (hF : Accurate jump F G δ ε)
    (hB : 0 ≤ B) (hG : ∀ x y, |G y - G x| ≤ ε + B * q x y)
    {i j m : ℕ} (hij : i ≤ j) (hjm : j < m)
    {H : (ℕ → S) → ℝ} (hp : Past i H) (hH : ∀ x, |H x| ≤ 1) :
    |E a jump m (fun x => H x * F (x (j+1))) - E a jump m (fun x => H x * F (x j)) -
      δ * E a jump m (fun x => H x * G (x i))| ≤
        2 * ε * δ + δ * B * (C * δ * (j-i : ℝ)) := by
  have hh : Past j (fun (x : ℕ → S) y => H x * F y) := by
    intro x y he
    simp only [hp x y (fun k hk => he k (hk.trans hij))]
  rw [increment a jump hjm _ hh]
  have hmul : δ * E a jump m (fun x => H x * G (x i)) =
      E a jump m (fun x => δ * (H x * G (x i))) := Finset.mul_expect _ _ _
  rw [hmul, sub]
  have hd := h.time
  apply le_trans (abs_E a jump m (g := fun x => 2 * ε * δ + δ * B * q (x i) (x j)) ?_)
  · have hb := (moments a jump h hij hjm.le).1
    unfold E at *
    rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
    gcongr
  intro x
  rw [← Finset.mul_expect, show H x * (𝔼 d, F (jump (x j) d)) - H x * F (x j) -
    δ * (H x * G (x i)) = H x * (((𝔼 d, F (jump (x j) d)) - F (x j) - δ * G (x j)) +
      δ * (G (x j) - G (x i))) by ring, abs_mul]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (hH x))
  apply le_trans (abs_add_le _ _)
  rw [abs_mul, abs_of_nonneg hd]
  linarith [hF (x j), mul_le_mul_of_nonneg_left (hG (x i) (x j)) hd]

theorem drift (h : Bounds jump q C δ ε) (hF : Accurate jump F G δ ε)
    (hB : 0 ≤ B) (hG : ∀ x y, |G y - G x| ≤ ε + B * q x y)
    {i j m : ℕ} (hij : i ≤ j) (hjm : j ≤ m)
    {H : (ℕ → S) → ℝ} (hp : Past i H) (hH : ∀ x, |H x| ≤ 1) :
    |E a jump m (fun x => H x * F (x j)) - E a jump m (fun x => H x * F (x i)) -
      δ * (j-i : ℝ) * E a jump m (fun x => H x * G (x i))| ≤
        2 * ε * (δ * (j-i : ℝ)) + B * C * (δ * (j-i : ℝ)) ^ 2 := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have H₁ := drift_step a jump h hF hB hG hij hjm hp hH
    have H₂ := ih (by omega)
    have h₀ : (0 : ℝ) ≤ j - (i : ℝ) := sub_nonneg.mpr (by exact_mod_cast hij)
    have hb := mul_nonneg (mul_nonneg hB h.pos) (sq_nonneg δ)
    rw [abs_le] at H₁ H₂ ⊢
    push_cast
    constructor <;> linarith [mul_nonneg hb h₀]

end Walk

theorem modulus [MetricSpace S] [CompactSpace S] {q : S → S → ℝ}
    (hq : ∀ x y, dist x y ^ 2 ≤ q x y) {G : S → ℝ}
    (hc : Continuous G) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |G y - G x| ≤ ε + B * q x y := by
  obtain ⟨δ,hd,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) ε hε
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨2 * |M| / δ^2, by positivity, fun x y => ?_⟩
  rcases lt_or_ge (dist x y) δ with hxy | hxy
  · have hh := h (a := y) (b := x) (by rwa [dist_comm])
    rw [Real.dist_eq] at hh
    exact hh.le.trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) ((sq_nonneg _).trans (hq _ _))))
  · have hb : δ^2 ≤ q x y := (pow_le_pow_left₀ hd.le hxy 2).trans (hq _ _)
    have hx := hM x (Set.mem_univ _)
    have hy := hM y (Set.mem_univ _)
    rw [Real.norm_eq_abs] at hx hy
    calc
      _ ≤ 2 * |M| := by linarith [abs_sub (G y) (G x), le_abs_self M]
      _ = 2 * |M| / δ^2 * δ^2 := by field_simp
      _ ≤ _ := le_add_of_nonneg_of_le hε.le (mul_le_mul_of_nonneg_left hb (by positivity))

end FlagAreas.Construction
