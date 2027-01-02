module

public import FlagAreas.Atlas.Velocity

/-! Orthogonal line projections and their infinitesimal action. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal FlagAreas.Atlas Manifold

@[expose] public noncomputable section

namespace FlagAreas.Riemann

open FlagAreas.Normal FlagAreas.Atlas
variable {n : ℕ} {A B : Mat n} {U V : Frame n} {W : FullFlag n} {x : Space n}


def axis (j : Fin n) : Mat n := single j j 1

def conjugate (U : Frame n) (A : Mat n) := (U : Mat n) * A * (U : Mat n)ᴴ

def line (j : Fin n) (W : FullFlag n) := conjugate (rep W) (axis j)

theorem conjugate_axis (U : Frame n) (i j k : Fin n) :
    conjugate U (axis j) i k = U i j * conj (U k j) := by
  simp [conjugate,axis,Matrix.mul_apply,Matrix.single_apply,ite_and]

theorem line_flag (U : Frame n) (j : Fin n) :
    line j (flag U) = conjugate U (axis j) := by
  ext i k
  rw [line,conjugate_axis,conjugate_axis]
  exact congrFun (projectors_flag U k) (i,j)

theorem conjugate_trace (U : Frame n) (A B : Mat n) :
    (conjugate U A * conjugate U B).trace = (A * B).trace := by
  have H : (U : Mat n)ᴴ * (U : Mat n) = 1 := U.property.1
  unfold conjugate
  simp only [mul_assoc,← mul_assoc (U : Mat n)ᴴ (U : Mat n),H,one_mul]
  rw [Matrix.trace_mul_comm, mul_assoc, mul_assoc, H, mul_one]

def bracket (A : Mat n) (j : Fin n) := A * axis j - axis j * A

theorem axis_square (j : Fin n) : axis j * axis j = axis j := by simp [axis]

theorem axis_zero (ha : Horizontal A) (j : Fin n) : axis j * A * axis j = 0 := by
  ext k l
  simp [axis,Matrix.mul_apply,Matrix.single_apply,ite_and,Finset.sum_ite_irrel,ha j]



theorem bracket_pair (ha : Horizontal A) (hb : Horizontal B) (j : Fin n) :
    (bracket A j * bracket B j).trace =
      -((axis j * (B * A)).trace) - (axis j * (A * B)).trace := by
  have E : A * axis j * (B * axis j) = 0 := by
    rw [← mul_assoc,mul_assoc A,mul_assoc A,axis_zero hb,mul_zero]
  have F : axis j * A * (axis j * B) = 0 := by rw [← mul_assoc,axis_zero ha,zero_mul]
  have G : A * axis j * (axis j * B) = A * axis j * B := by
    rw [← mul_assoc,mul_assoc A,axis_square]
  unfold bracket
  rw [sub_mul,mul_sub,mul_sub,E,F,G,zero_sub,sub_zero,trace_sub,trace_neg,
    trace_mul_cycle,trace_mul_comm (B*A),← mul_assoc (axis j * A),
    trace_mul_cycle (axis j * A) B,← mul_assoc (axis j) (axis j),axis_square,mul_assoc (axis j) A]

theorem bracket_sum (ha : Horizontal A) (hb : Horizontal B) :
    (∑ j, (bracket A j * bracket B j).trace) = -(A * B).trace - (A * B).trace := by
  simp_rw [bracket_pair ha hb]
  rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib,← trace_sum,← trace_sum,
    ← Matrix.sum_mul,← Matrix.sum_mul,show ∑ j : Fin n, axis j = 1 from Matrix.sum_single_one,
    one_mul,one_mul,Matrix.trace_mul_comm B A]


def speed (j : Fin n) (U : Frame n) (x : Space n) :=
  conjugate U (bracket x j)

theorem speed_metric (U : Frame n) (x y : Space n) :
    (∑ j, (speed j U x * speed j U y).trace.re) / 4 = metric (x : Mat n) (y : Mat n) := by
  simp only [speed,conjugate_trace]
  rw [← Complex.re_sum,bracket_sum (horiz_val x) (horiz_val y),metric]
  simp only [Complex.sub_re,Complex.neg_re]
  ring

end FlagAreas.Riemann
