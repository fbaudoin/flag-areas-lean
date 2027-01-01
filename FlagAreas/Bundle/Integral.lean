module

public import FlagAreas.Bundle.Vertical
public import FlagAreas.Driver.Matrix

/-! The connection integral, including symmetric endpoint sums. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Bundle

variable {n : ℕ} {r : Fin n}
variable {A B D : Mat n} {U : Frame n}

open Complex
open MeasureTheory Driver Area
open scoped NNReal Matrix.Norms.Operator

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Frame n} {Y : Noise n Ω}
    {t : ℝ} {M : Mesh t}

def step (a : ℝ) (j : Fin n) (U V : Frame n) : ℝ :=
  (1-a) * eta U ((V : Mat n) - (U : Mat n)) j + a * eta V ((V : Mat n) - (U : Mat n)) j

theorem self (U : Frame n) (j : Fin n) : eta U U j = 0 := by
  rw [eta_apply,column_pair]
  simp

theorem reverse (A B : Mat n) (j : Fin n) : eta A B j = -eta B A j := by
  rw [eta_apply,eta_apply,Complex.im_sum,Complex.im_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp
  ring

theorem step_eq (a : ℝ) (j : Fin n) (U V : Frame n) :
    step a j U V = Real.sqrt 2 * Driver.increment (direction j j) (U,V) := by
  have H : metric (Geometry.vertical j) ((U : Mat n)ᴴ * (V : Mat n) - 1) =
      metric ((U : Mat n)ᴴ * (V : Mat n) - 1) (Geometry.vertical j) := by
    rw [metric,trace_mul_comm,metric]
  simp only [step,map_sub,Pi.sub_apply,self,reverse (V : Mat n) U,sub_zero,
    Driver.increment,direction,lt_self_iff_false,ite_false,H,metric_vertical,
    Matrix.sub_apply,one_apply_eq,Complex.sub_im,one_im]
  change (1-a) * eta U V j + a * (0 - -eta U V j) =
    Real.sqrt 2 * ((eta U V j) * Real.sqrt 2 / 2)
  nlinarith [congrArg (fun y : ℝ => eta U V j * y) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]

theorem integral [IsProbabilityMeasure P] (h : Developed P ℱ X Y)
    (ht : 0 ≤ t) (M : Mesh t) (a : ℝ) (j : Fin n) :
    TendstoInMeasure P (meshSum (step a j) X M) atTop
      (fun ω => Real.sqrt 2 * Y j j t ω) := by
  have H := scalar ((h j j).2 t ht M) (Real.sqrt 2)
  unfold meshSum
  simpa only [meshSum,increments,view,step_eq,Finset.mul_sum] using H

open ProbabilityTheory

theorem diagonal_zero [IsProbabilityMeasure P] (h : Developed P ℱ X Y)
    (b : Brownian P ℱ Y (off n)) (ht : 0 ≤ t) (j : Fin n) :
    ∀ᵐ ω ∂P, Y j j t ω = 0 := by
  have K := b.law.coordinate h le_rfl ht j j
  have H := K.map_eq
  simp [off] at H
  have E : ∀ᵐ z ∂P.map (fun x => Y j j t x - Y j j 0 x), z = 0 := by rw [H];simp
  filter_upwards [ae_of_ae_map K.aemeasurable E,b.paths] with ω hx hp
  simpa only [(hp j j).1,sub_zero] using hx

theorem horizontal_integral [IsProbabilityMeasure P] (p : ContinuousFrame P ℱ X)
    (hp : MatrixProblem horizontalDir P ℱ X) (ht : 0 ≤ t) (M : Mesh t) (a : ℝ) (j : Fin n) :
    TendstoInMeasure P (meshSum (step a j) X M) atTop (fun _ => 0) := by
  obtain ⟨Y,b⟩ := Driver.horizontal p hp
  apply (integral b.recover ht M a j).congr (fun _ => .rfl)
  filter_upwards [diagonal_zero b.recover b.drivers ht j] with ω hx
  simp [hx]

end FlagAreas.Bundle
