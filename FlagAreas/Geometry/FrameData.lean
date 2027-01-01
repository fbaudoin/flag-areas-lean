module

public import FlagAreas.Geometry.Polar

/-! Identification of the complex row characteristics from matrix noise. -/

open Matrix Complex
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Geometry

variable {n : ℕ}

abbrev Directions (n : ℕ) := Fin n → Fin n → Mat n

/-- Each real driver acts by right multiplication. The drift is the
half-sum of the second derivatives of the matrix exponential curves. -/
def matrixData (D : Directions n) (z : Row n) : RowData n where
  drift j := (1 / 2 : ℂ) * entry z j (∑ i, ∑ l, (D i l)^2)
  zz j k := ∑ i, ∑ l, entry z j (D i l) * entry z k (D i l)
  zb j k := ∑ i, ∑ l, entry z j (D i l) * conj (entry z k (D i l))

theorem entry_one (z : Row n) (j : Fin n) : entry z j 1 = z j := by
  simp [entry, Matrix.one_apply]

theorem row_norm (U : Frame n) (r : Fin n) :
    ∑ i, U r i * conj (U r i) = 1 := by
  simp only [← mass_cast (U r), ← ofReal_sum]
  exact (congrArg Complex.ofReal (weights_sum U r)).trans ofReal_one

theorem horizontal_data (U : Frame n) (r : Fin n) :
    matrixData horizontalDir (U r) = rowModel 0 (U r) := by
  unfold matrixData rowModel
  congr 1
  · funext j
    rw [sum_horizontal_sq, map_smul, entry_one, smul_eq_mul]
    simp
    ring
  · funext j k
    refine (horizontal_mul (U r) (U r) j k).trans ?_
    by_cases h : j = k <;> simp [h, delta]
  · funext j k
    refine (horizontal_mul_conj (U r) (U r) j k).trans ?_
    rw [row_norm]
    by_cases h : j = k <;> simp [h, delta]
    ring

theorem unitary_data (U : Frame n) (r : Fin n) :
    matrixData direction (U r) = rowModel delta (U r) := by
  unfold matrixData rowModel
  congr 1
  · funext j
    rw [sum_direction_sq, map_smul, entry_one, smul_eq_mul]
    simp [delta]
    ring
  · funext j k
    refine (noise_mul (U r) (U r) j k).trans ?_
    simp
  · funext j k
    refine (frame_mul_conj U r r j k).trans ?_
    by_cases h : j = k <;> simp [h, delta]

end FlagAreas.Geometry
