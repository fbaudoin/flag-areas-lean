module

public import FlagAreas.Construction.Walk
public import FlagAreas.Construction.Modification

/-! Second and fourth moment estimates for walks with a frozen starting point. -/

open Filter MeasureTheory Topology
open scoped BigOperators

@[expose] public noncomputable section

namespace FlagAreas.Construction

namespace Walk

variable {S D : Type*} [Fintype D] [Nonempty D] (start : S) (jump : S → D → S)
    {q : S → S → ℝ} {C δ ε : ℝ}

/-- The two inequalities only need to hold uniformly at one step. -/
structure Bounds (jump : S → D → S) (q : S → S → ℝ) (C δ ε : ℝ) : Prop where
  diag : ∀ a, q a a = 0
  pos : 0 ≤ C
  time : 0 ≤ δ
  second : ∀ a b, (𝔼 d, q a (jump b d)) - q a b ≤ C * δ
  fourth : ∀ a b, (𝔼 d, q a (jump b d)^2) - q a b ^ 2 ≤
    C * δ * q a b + ε * δ

theorem moments (h : Bounds jump q C δ ε) {i j m : ℕ} (hij : i ≤ j) (hjm : j ≤ m) :
    E start jump m (fun x => q (x i) (x j)) ≤ C * δ * (j-i : ℝ) ∧
    E start jump m (fun x => q (x i) (x j)^2) ≤
      (C * δ * (j-i : ℝ))^2 + ε * δ * (j-i : ℝ) := by
  induction j, hij using Nat.le_induction with
  | base => simp [E, h.diag]
  | succ j hij ih =>
    obtain ⟨h₂,h₄⟩ := ih (by omega)
    have hq : Past j (fun x : ℕ → S => q (x i)) := by
      intro x y he
      simp only [he i hij]
    have hr : Past j (fun (x : ℕ → S) b => q (x i) b ^ 2) := by
      intro x y he
      simp only [he i hij]
    constructor
    · have he := increment start jump hjm (fun x => q (x i)) hq
      have hb := upper start jump m (f := fun x => (𝔼 d, q (x i) (jump (x j) d)) -
        q (x i) (x j)) (fun x => h.second (x i) (x j))
      push_cast
      linarith
    · have he := increment start jump hjm (fun x b => q (x i) b ^ 2) hr
      have hb : E start jump m (fun x =>
          (𝔼 d, q (x i) (jump (x j) d)^2) - q (x i) (x j)^2) ≤
          C * δ * E start jump m (fun x => q (x i) (x j)) + ε * δ := by
        unfold E
        rw [Finset.mul_expect, ← Fintype.expect_const (ι := Fin m → D) (ε * δ),
          ← Finset.expect_add_distrib]
        exact Finset.expect_le_expect fun w _ => h.fourth _ _
      have hp := mul_nonneg h.pos h.time
      have hj : (i : ℝ) ≤ j := by exact_mod_cast hij
      push_cast
      linarith [sq_nonneg (C * δ), mul_le_mul_of_nonneg_left h₂ hp, mul_nonneg (sq_nonneg (C * δ)) (sub_nonneg.mpr hj)]

end Walk
end FlagAreas.Construction
