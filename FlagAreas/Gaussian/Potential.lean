module

public import FlagAreas.Endpoint.Comparison

/-! Half the conditional variance rate and the radial killing term. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching FlagAreas.Geometry FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t : ℝ} {Y A : ℝ → Ω → Coord n}
    {D : Directions n} {B : Cov n} {r : Fin n} {V : Frame n} {U : ℝ → Ω → Frame n}

def cov (B : Cov n) (x : Coord n) : Cov n :=
  fun j k => (jointData x).aa j k + 2 * B j k

def potential (B : Cov n) (u x : Coord n) := quadratic (cov B x) u / 2

theorem potential_nonneg (h : matrixData D (V r) = rowModel B (V r))
    (hv : InChart V r) (u : Coord n) : 0 ≤ potential B u (weights V r) := by
  let a (i l j : Fin n) := (entry (V r) j (D i l) / V r j).im
  have E (j k : Fin n) : cov B (weights V r) j k =
      ∑ i, ∑ l, a i l j * a i l k := by
    have H := congrArg (fun c : RowData n => (c.polar (V r)).aa j k) h
    simp only [matrixData_sum,sumRows_polar,sumData,singleRow_polar,curveData,
      model_aa _ _ (weight_pos V r hv)] at H
    exact H.symm
  have Q : quadratic (cov B (weights V r)) u = ∑ i, ∑ l, (∑ j, a i l j * u j)^2 := by
    simp only [quadratic,E,Finset.sum_mul,sq,Finset.mul_sum]
    apply Finset.sum_comm.trans
    conv_lhs =>
      arg 2; ext l
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs =>
      arg 2; ext l
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  unfold potential
  rw [Q]
  positivity

def radial (u : Coord n) (k : Index n) : Test n := fun x _ => mixed u k x 0

theorem radial_smooth (u : Coord n) (k : Index n) : SmoothTest (radial u k) := by
  intro p hp
  exact (mixed_smooth u k (p.1,0) hp).comp (f := fun z : Coord n × Coord n => (z.1,0))
    p (by fun_prop)

theorem cancellation (B : Cov n) (u : Coord n) (k : Index n) (x a : Coord n) :
    angularGenerator B (radial u k) x a -
      ↑(potential B u x) * mixed u k x 0 = angularGenerator B (mixed u k) x 0 := by
  simp only [angularGenerator,← jointData_apply,Characteristics.apply,radial,
    jointData,Complex.ofReal_zero,zero_mul,zero_div,add_zero,mixed_angle]
  have z (i j : Fin n) : D j (D i (radial u k x)) a = 0 := by simp [radial,FlagAreas.D]
  simp only [z,mul_zero,add_zero,Finset.sum_const_zero,potential,quadratic,cov,jointData,
    Complex.ofReal_div,Complex.ofReal_sum,Finset.sum_div,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_sub_assoc,add_assoc]
  congr 1
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring


theorem potential_meas (B : Cov n) (u : Coord n) : Measurable (potential B u) := by
  unfold potential quadratic cov jointData
  dsimp only
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro i _
  apply Finset.measurable_fun_sum
  intro j _
  by_cases h : i = j <;> simp only [h,ite_true,ite_false] <;> fun_prop

theorem potential_cont (B : Cov n) (u : Coord n) {x : Coord n} (hx : ∀ i, 0 < x i) :
    ContinuousAt (potential B u) x := by
  have h (i j : Fin n) : ContinuousAt (fun y => cov B y i j) x := by
    by_cases e : i = j <;> simp only [cov,jointData,e,ite_true,ite_false] <;>
      fun_prop (disch := exact (hx _).ne')
  unfold potential quadratic
  fun_prop

end FlagAreas.Gaussian
