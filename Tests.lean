module

import FlagAreas

open FlagAreas MeasureTheory
open scoped NNReal

-- The zero-frequency value is one in every dimension.
example (n : ℕ) (hn : 2 ≤ n) : charFun (limitLaw n) (0 : State n) = 1 := by
  rw [charFun_limitLaw hn]
  simp [limitValue]

-- In dimension two the transform on a coordinate axis has unit scale.
example (s : ℝ) :
    charFun (limitLaw 2) (WithLp.toLp 2 ![s, (0 : ℝ)]) = (Real.exp (-|s|) : ℂ) := by
  rw [charFun_limitLaw (by decide)]
  norm_num [limitValue, Fin.sum_univ_two]

-- The ordered sum includes both (0,1) and (1,0).
example : crossTerm ![(1 : ℝ), 1] = 4 := by
  norm_num [crossTerm, Fin.sum_univ_two, Finset.univ_fin2]

example : crossTerm ![(1 : ℝ), -1] = 0 := by
  norm_num [crossTerm, Fin.sum_univ_two, Finset.univ_fin2]

-- Equal signs add two units of decay in dimension two. Opposite signs cancel.
example : rate ![(1 : ℝ), 1] = 4 := by
  norm_num [rate, crossTerm, Fin.sum_univ_two, Finset.univ_fin2]

example : rate ![(1 : ℝ), -1] = 2 := by
  norm_num [rate, crossTerm, Fin.sum_univ_two, Finset.univ_fin2]

-- In the round case a common frequency cancels the angular correction.
example : quadratic (berger 1) ![(1 : ℝ), 1] = 0 := by
  rw [quadratic_berger]
  norm_num [Fin.sum_univ_two]

example : quadratic (berger 1) ![(1 : ℝ), -1] = 2 := by
  rw [quadratic_berger]
  norm_num [Fin.sum_univ_two]

-- The pivot need not be the last row. Even a one-dimensional flag
-- gives the correct simplex mass and the empty affine column.
open FlagAreas.Geometry
example : weights (1 : Frame 1) 0 0 = 1 := by
  simpa using weights_sum (1 : Frame 1) 0

example (U : Frame 1) : radiusSq U 0 0 = 0 := by
  simp [radiusSq]

-- The lower triangle is the imaginary direction, orthogonal to the real one.
example : metric (direction (0 : Fin 2) 1) (direction 1 0) = 0 := by
  simp [metric_direction]

example (i : Fin 2) : metric (vertical i) (vertical i) = 1 := by
  simpa [direction] using metric_direction i i i i

-- One pair at the midpoint. The radial variables move in opposite
-- directions, while the two angles share the same noise.
example : (edgeData ![(1 : ℝ) / 2, 1 / 2]).rr 0 1 = -1 ∧
    (edgeData ![(1 : ℝ) / 2, 1 / 2]).aa 0 1 = 1 := by
  rw [edgeData_eq (by intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp) (by norm_num [Fin.sum_univ_two])]
  norm_num [jointData]

-- The real and imaginary off-diagonal directions cancel in the
-- unconjugated square. Transposing one factor changes the answer.
example : (∑ a, ∑ b, direction a b (0 : Fin 2) 1 * direction a b 0 1) = 0 := by
  rw [basis_cov]
  simp

example : (∑ a, ∑ b, direction a b (0 : Fin 2) 1 * direction a b 1 0) = -2 := by
  rw [basis_cov]
  simp

-- In the non-pivot slot the move 1 → i contributes -1/2.
example : Area.leftStep (0 : Fin 2) 0 (fun _ _ => 1) (fun _ _ => Complex.I) = -1 / 2 := by
  norm_num [Area.leftStep, show Finset.univ.erase (0 : Fin 2) = {1} by decide]

example (r j : Fin n) (U V : Frame n) (h : flag U = flag V) (W : Mat n) :
    Area.leftStep r j (chart U r) W = Area.leftStep r j (chart V r) W := by
  rw [← flag_chart, h, flag_chart]

-- Both endpoints have modulus one, so their average has the same sign.
example : Area.endpointStep (1/2) (0 : Fin 2) 0 (fun _ _ => 1) (fun _ _ => Complex.I) =
    -1 / 2 := by
  norm_num [Area.endpointStep, Area.leftStep, show Finset.univ.erase (0 : Fin 2) = {1} by decide]

-- At a column's own index the unconjugated quadratic variation is zero.
example (U : Frame n) (r k j : Fin n) (h : InChart U r) :
    ∑ i, ∑ l, affineNoise U r k j i l * affineNoise U r k j i l = 0 := by
  simp [affine_mul U r h]

-- In the same column the diagonal conjugate bracket is positive.
example (U : Frame n) (r k j : Fin n) (h : InChart U r) (hk : k ≠ r) :
    (∑ i, ∑ l, affineNoise U r k j i l * star (affineNoise U r k j i l)).re =
      2 * ((1 + radiusSq U r j) * (1 + ‖chart U r k j‖^2)) := by
  simp only [Complex.star_def]
  rw [affine_mul_conj U r h hk hk]
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  left
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
