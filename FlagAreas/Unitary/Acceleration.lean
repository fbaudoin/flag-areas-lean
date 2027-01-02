module

public import FlagAreas.Unitary.Submersion

/-! The second derivatives of the line projectors have zero total tangential part. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal FlagAreas.Atlas Manifold

@[expose] public noncomputable section

namespace FlagAreas.Unitary

variable {n : ℕ} {A B : Mat n} {U V : Frame n}
open Atlas (straighten patch straighten_skew straighten_smooth straighten_deriv
  patch_apply straighten_zero inverse_smooth inverse_zero origin_target origin)

variable {x : Lie n}

local notation "I" => 𝓘(ℝ, Lie n)
local notation "J" => 𝓘(ℝ, Mat n)
attribute [local instance high] Riemann.matrixTopology

open Bundle
open scoped FlagAreas.Riemann
attribute [local instance] tanNormable Riemann.tanNormable
local notation "K" => 𝓘(ℝ, Atlas.Space n)

open Riemann (axis bracket conjugate push line axis_square axis_zero)


def second (A : Mat n) (j : Fin n) := A * bracket A j - bracket A j * A

theorem second_bracket (h : Horizontal A) (j : Fin n) :
    bracket (second A j) j = bracket (A * A) j := by
  let P := axis j
  have E : P * A * P = 0 := axis_zero h j
  have F : P * P = P := axis_square j
  have G : A * P * A * P = 0 := by rw [mul_assoc,mul_assoc A P,← mul_assoc P,E,mul_zero]
  have H : P * A * P * A = 0 := by rw [E,zero_mul]
  change (A * (A * P - P * A) - (A * P - P * A) * A) * P -
    P * (A * (A * P - P * A) - (A * P - P * A) * A) = A * A * P - P * (A * A)
  simp only [mul_sub,sub_mul,← mul_assoc,G,H,F]
  rw [mul_assoc (A * A),F]
  abel

theorem second_normal (h : Horizontal A) (B : Mat n) :
    ∑ j, (second A j * bracket B j).trace = 0 := by
  have E (j : Fin n) : (second A j * bracket B j).trace =
      - (bracket (A * A) j * B).trace := by
    rw [← second_bracket h j]
    simp only [bracket,mul_sub,sub_mul,trace_sub]
    rw [trace_mul_cycle',← mul_assoc,← mul_assoc]
    abel
  simp_rw [E,bracket,sub_mul,trace_sub]
  rw [Finset.sum_neg_distrib,Finset.sum_sub_distrib,← trace_sum,← trace_sum,
    ← Matrix.sum_mul,← Matrix.sum_mul,← Matrix.mul_sum,← Matrix.sum_mul,
    show ∑ j : Fin n, axis j = 1 from Matrix.sum_single_one,mul_one,one_mul,sub_self,neg_zero]

end FlagAreas.Unitary
