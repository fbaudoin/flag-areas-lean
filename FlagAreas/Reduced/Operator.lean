module

public import FlagAreas.Reduced.Coordinates
public import FlagAreas.SimplexJacobi.Eigen

/-! The differential operator in independent coordinates and its barycentric lift. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral FlagAreas.SimplexJacobi

@[expose] public noncomputable section

namespace FlagAreas.Reduced

open FlagAreas.Koornwinder (rest)
variable {n : ℕ} {u : Shape (n+1)} {x : Coord n}


def generator (u : Shape (n+1)) (f : Coord n → ℝ) (x : Coord n) :=
  ∑ i, (x i * partialAt i (partialAt i f) x + (u i.castSucc).val * partialAt i f x -
    x i * ((∑ j, x j * partialAt j (partialAt i f) x) + sum u * partialAt i f x))

theorem drop_update (y : Coord (n+1)) (i : Fin n) (z : ℝ) :
    drop (Function.update y i.castSucc z) = Function.update (drop y) i z := by
  funext j
  by_cases h : j = i
  · subst j; simp [drop]
  simp [drop,h]

theorem drop_update_last (y : Coord (n+1)) (z : ℝ) :
    drop (Function.update y (Fin.last n) z) = drop y := by
  funext j
  simp [drop]

theorem partial_drop (f : Coord n → ℝ) (i : Fin n) :
    partialAt i.castSucc (f ∘ drop) = (partialAt i f) ∘ drop := by
  funext y
  simp only [partialAt,Function.comp_apply,drop_update]
  rfl

theorem partial_last (f : Coord n → ℝ) :
    partialAt (Fin.last n) (f ∘ drop) = fun _ => 0 := by
  funext y
  simp [partialAt,drop_update_last]

theorem project (u : Shape (n+1)) (f : Coord n → ℝ) (y : Coord (n+1)) :
    SimplexJacobi.generator u (f ∘ drop) y = generator u f (drop y) := by
  rw [SimplexJacobi.generator,Fin.sum_univ_castSucc]
  simp only [partial_last,partial_drop]
  have hz (i : Fin (n+1)) : partialAt i (fun _ => 0) y = 0 := by simp [partialAt]
  simp only [hz,mul_zero,add_zero,Finset.sum_const_zero,sub_zero]
  unfold generator
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_castSucc]
  simp only [partial_drop,partial_last,mul_zero,add_zero]
  rfl

end FlagAreas.Reduced
