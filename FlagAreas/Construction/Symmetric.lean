module

public import FlagAreas.Construction.Taylor

/-! The symmetric direction law has generator one half the sum of squares. -/

open Filter Topology
open scoped BigOperators

@[expose] public noncomputable section

namespace FlagAreas.Construction

abbrev Choice (n : ℕ) := Fin n × Fin n × Bool

variable {n : ℕ} [NeZero n]

def radius (n k : ℕ) := (n : ℝ) * Real.sqrt (mesh k)

omit [NeZero n] in
theorem radius_zero (n : ℕ) : Tendsto (radius n) atTop (𝓝 0) := by
  unfold radius
  simpa using (mesh_zero.sqrt.const_mul (n:ℝ))

omit [NeZero n] in
theorem radius_sq (n k : ℕ) : radius n k ^ 2 = (n:ℝ)^2 * mesh k := by
  rw [radius, mul_pow, Real.sq_sqrt (mesh_pos k).le]

theorem average_error {f : Choice n → ℝ} {a : Fin n → Fin n → ℝ} {z ε : ℝ} {k : ℕ}
    (h : ∀ i j, |(f (i,j,true) + f (i,j,false))/2 - z -
      radius n k ^ 2 / 2 * a i j| ≤ ε * mesh k) :
    |(𝔼 d, f d) - z - mesh k * ((∑ i, ∑ j, a i j)/2)| ≤ ε * mesh k := by
  let R (i j : Fin n) :=
    (f (i,j,true) + f (i,j,false))/2 - z - radius n k ^ 2 / 2 * a i j
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have he : (𝔼 d, f d) - z - mesh k * ((∑ i, ∑ j, a i j)/2) =
      (∑ i, ∑ j, R i j) / (n:ℝ)^2 := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [Choice, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      Fintype.sum_prod_type, Fintype.sum_bool, R, radius_sq, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  rw [he, abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)^2), div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ε * mesh k :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h i j))
    _ = _ := by simp; ring

theorem symmetric_error {X : Type*} [MetricSpace X] [CompactSpace X]
    {f g h : Fin n → Fin n → X → ℝ → ℝ} {z : X → ℝ}
    (hc : ∀ i j, Curves (f i j) (g i j) (h i j))
    (hz : ∀ i j x, f i j x 0 = z x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x,
      |(𝔼 d : Choice n, f d.1 d.2.1 x (if d.2.2 then radius n k else -radius n k)) - z x -
        mesh k * ((∑ i, ∑ j, h i j x 0)/2)| ≤ ε * mesh k := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have H := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (hc i j).symmetric (radius_zero n) (show 0 < ε / (n:ℝ)^2 by positivity)
  filter_upwards [H] with k hk x
  apply average_error
  intro i j
  have he := hk i j x
  rw [hz, show ε / (n:ℝ)^2 * radius n k ^ 2 = ε * mesh k by rw [radius_sq]; field_simp] at he
  exact he

end FlagAreas.Construction
