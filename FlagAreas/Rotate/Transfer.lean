module

public import FlagAreas.Rotate.Family

/-! Composition in all coordinates and change of the basis of stochastic integrals. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Rotate

open Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {r : Fin n} {φ : Mat n → ℝ} {K : Coefficients n} {δ : ℝ}



variable {F : Family n} {d : Rates n} {Y : Noise n Ω}

def pull (F : Family n) (K : Coefficients n) : Coefficients n :=
  fun i j V => mixture F (row K V) i j V

theorem pull_pair (F : Family n) (K : Coefficients n) (z : Mat n × Mat n) :
    Driver.firstOrder (pull F K) z =
      ∑ i, ∑ j, Driver.weighted (K i j) (Driver.firstOrder (F (i,j))) z := by
  change Driver.firstOrder (mixture F (row K z.1)) z = _
  rw [mix_pair,Fintype.sum_prod_type]
  rfl

theorem Transform.approximate (h : Transform P ℱ U F Y) (rot : Rotation r F c d)
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (hi : Inside P U r) (hK : ∀ i j, Smooth r (K i j))
    (ht : 0 ≤ T) (M : Mesh T) :
    Close P (itoSum K U Y M) (meshSum (view (Driver.firstOrder (pull F K))) U M) := by
  have H := Driver.sum Finset.univ fun i _ => Driver.sum Finset.univ fun j _ =>
    close_diff.mp (composition p hp hi (h i j) (rot.regular (i,j)).pair (hK i j) ht M)
  simp only [Finset.sum_const_zero,Finset.sum_sub_distrib] at H
  apply close_diff.mpr
  apply H.congr_left
  intro N
  filter_upwards with x
  unfold itoSum
  congr 1
  simp only [meshSum,increments,view,pull_pair]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]

theorem Transform.transfer (h : Transform P ℱ U F Y) (rot : Rotation r F c d)
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (hi : Inside P U r) (hK : ∀ i j, Smooth r (K i j))
    {G : Coefficients n} (he : ∀ V : Frame n, InChart V r → ∀ i j, pull F K i j V = G i j V)
    (ht : 0 ≤ T) (M : Mesh T) {Z : Ω → ℝ}
    (hz : TendstoInMeasure P (meshSum (view (Driver.firstOrder G)) U M) atTop Z) :
    TendstoInMeasure P (itoSum K U Y M) atTop Z := by
  apply near (h.approximate rot p hp hi hK ht M)
  apply hz.congr_left
  intro N
  filter_upwards [hi] with x hx
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [increments,view,Driver.firstOrder,Driver.weighted,
    he _ (hx _ (M.nonneg ht N l))]

end FlagAreas.Rotate
