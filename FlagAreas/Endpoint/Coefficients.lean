module

public import FlagAreas.Endpoint.Modes

/-! The triangular Jacobi coefficients at the manuscript's time 2t. -/

open Filter Topology Complex Function

@[expose] public noncomputable section

namespace FlagAreas.Endpoint

variable {n : ℕ}

def gain (u : Coord n) (k : Index n) (i : Fin n) : ℝ :=
  2 * k i * (|u i| + k i)

def interaction (u : Coord n) (k : Index n) (i j : Fin n) : ℝ :=
  |u i| * k j + k i * |u j| + 2 * k i * k j

def loss (u : Coord n) (d : ℕ) : ℝ :=
  2 * d * ((d : ℝ) + n - 1 + ∑ j, |u j|)

theorem interaction_diag (u : Coord n) (k : Index n) (i : Fin n) :
    interaction u k i i = gain u k i := by
  unfold interaction gain
  ring

theorem loss_eq (u : Coord n) (k : Index n) :
    loss u (degree k) =
      (∑ i, (2 * ((n:ℝ)-1) * k i + gain u k i)) +
        ∑ i, ∑ j ∈ Finset.univ.erase i, interaction u k i j := by
  have he (i : Fin n) : gain u k i + ∑ j ∈ Finset.univ.erase i, interaction u k i j =
      ∑ j, interaction u k i j := by
    rw [add_comm, ← interaction_diag, Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  rw [Finset.sum_add_distrib, add_assoc, ← Finset.sum_add_distrib]
  simp_rw [he]
  simp only [loss, degree, Nat.cast_sum, interaction, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem diagonal_eq (u : Coord n) (k : Index n) (i : Fin n) (x : ℝ) (hx : 0 < x) :
    2 * x * (1 - x) * ((|u i|/2 + k i) / x * ((|u i|/2 + k i) / x) -
      (|u i|/2 + k i) / x^2) +
      2 * (1 - n * x) * ((|u i|/2 + k i) / x) +
      (1 - x) / (2 * x) * -(u i * u i) =
      gain u k i / x - (((n:ℝ)-1) * |u i| +
        (2 * ((n:ℝ)-1) * k i + gain u k i)) := by
  unfold gain
  field_simp
  ring_nf
  rw [sq_abs]
  ring

theorem off_eq (u : Coord n) (k : Index n) (i j : Fin n)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    -2 * x * y * (((|u i|/2 + k i)/x) * ((|u j|/2 + k j)/y)) +
      1/2 * -(u i * u j) =
      -((u i * u j + |u i * u j|)/2 + interaction u k i j) := by
  rw [abs_mul]
  unfold interaction
  field_simp
  ring

end FlagAreas.Endpoint
