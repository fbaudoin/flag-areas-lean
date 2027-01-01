module

public import FlagAreas.Polar.Twist
public import FlagAreas.Edges

/-! Pairwise radial and angular coefficients in the rotated basis. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Polar

open Driver Rotate

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {r : Fin n} {φ : Mat n → ℝ} {K : Coefficients n} {δ : ℝ}



variable {F : Family n} {d : Rates n} {Y : Noise n Ω}

variable (r k : Fin n)

def radial : Coefficients n := fun i j V =>
  if i < j then radialNoise (masses (V r)) i j k else 0

def angular : Coefficients n := fun i j V =>
  if j < i then angularNoise (masses (V r)) j i k
  else if i = j ∧ j = k then Real.sqrt 2 else 0

def massField : Coefficients n := fun i j V =>
  2 * (conj (V r k) * noise (V r) k i j).re

def angleField : Coefficients n := fun i j V =>
  (noise (V r) k i j / V r k).im

theorem upper (z : Row n) {i j : Fin n} (h : i < j) :
    noise z k i j = (if j = k then z i else 0) - (if i = k then z j else 0) := by
  simp [noise,direction,h,realDir,entry_single]

theorem lower (z : Row n) {i j : Fin n} (h : i < j) :
    noise z k j i =
      (if j = k then z i * Complex.I else 0) + (if i = k then z j * Complex.I else 0) := by
  simp [noise,direction,h,h.not_gt,imagDir,entry,Matrix.single_apply,ite_and,
    Finset.sum_add_distrib,mul_add,add_comm]

theorem radial_eq (i j : Fin n) (V : Mat n) :
    radial r k i j V = if i < j then
      (if j = k then 2 * ‖V r i‖ * ‖V r j‖ else 0) +
      (if i = k then -(2 * ‖V r j‖ * ‖V r i‖) else 0) else 0 := by
  simp [radial,radialNoise,edge,masses,Real.sqrt_sq]

theorem angular_eq (i j : Fin n) (V : Mat n) :
    angular r k i j V = if j < i then
      (if i = k then ‖V r j‖ / ‖V r i‖ else 0) +
      (if j = k then ‖V r i‖ / ‖V r j‖ else 0)
    else if i = j ∧ j = k then Real.sqrt 2 else 0 := by
  simp [angular,angularNoise,edge,masses,Real.sqrt_sq]

theorem radial_smooth (i j : Fin n) : Smooth r (radial r k i j) := by
  intro V h
  have H := (pivotProduct_ne r V).mp h
  have e (i : Fin n) := (eval_smooth r i).contDiffAt.norm ℝ (H i)
  simp only [show radial r k i j = _ from funext (radial_eq r k i j)]
  split_ifs <;> fun_prop

theorem angular_smooth (i j : Fin n) : Smooth r (angular r k i j) := by
  intro V h
  have H := (pivotProduct_ne r V).mp h
  have e (i : Fin n) := (eval_smooth r i).contDiffAt.norm ℝ (H i)
  have he (i j : Fin n) : ContDiffAt ℝ 2 (fun W : Mat n => ‖W r i‖ / ‖W r j‖) V :=
    (e i).div (e j) (norm_ne_zero_iff.mpr (H j))
  simp only [show angular r k i j = _ from funext (angular_eq r k i j)]
  split_ifs <;> fun_prop

end FlagAreas.Polar
