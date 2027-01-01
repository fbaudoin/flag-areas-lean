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
