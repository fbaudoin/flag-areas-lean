module

public import FlagAreas.Hopf.Projection

/-! Horizontal lifting of sphere tangents and the metric identity. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal FlagAreas.Atlas Manifold
open scoped FlagAreas.Unitary

@[expose] public noncomputable section

namespace FlagAreas.Hopf

open Berger Wirtinger Bundle
open FlagAreas.Metric (dot Covector symbol complexify sharp)
open FlagAreas.Unitary (Tangent velocity axesU)
attribute [local instance] Unitary.tanNormable
attribute [local instance high] Riemann.matrixTopology
variable {n : ℕ} {U : Frame n} {r : Fin n} {z v w : Row n}



def lower (z v : Row n) : Covector n :=
  LinearMap.toContinuousLinearMap
    (show Row n →ₗ[ℝ] ℝ from
      { toFun := Metric.metric speed z v
        map_add' := by
          intro a b
          simp only [Metric.metric,Metric.dot_add,Metric.dot_comm v (a+b),Metric.dot_comm v a,
            Metric.dot_comm v b]
          ring
        map_smul' := by
          intro c a
          simp only [Metric.metric,Metric.dot_comm v (c • a),Metric.dot_smul,Metric.dot_comm v a,
            RingHom.id_apply,smul_eq_mul]
          ring })

theorem lower_apply (z v w : Row n) : lower z v w = Metric.metric speed z v w := rfl

theorem sharp_lower (hz : OnSphere z) (hv : dot v z = 0) : sharp speed z (lower z v) = v := by
  let a := sharp speed z (lower z v)
  have ha : dot a z = 0 := Metric.sharp_tangent _ hz _
  by_contra h
  have H := Metric.positive speed_ne hz (sub_ne_zero.mpr h)
  have G := Metric.duality speed_ne hz (show dot (a - v) z = 0 by rw [Metric.dot_sub,ha,hv,sub_zero])
    (lower z v)
  change Metric.metric speed z a (a - v) = Metric.metric speed z v (a - v) at G
  change 0 < Metric.metric speed z (a - v) (a - v) at H
  rw [Metric.metric,Metric.dot_sub,Metric.dot_sub] at H
  unfold Metric.metric at G
  rw [Metric.dot_sub] at G
  linarith

theorem on (U : Frame n) (r : Fin n) : OnSphere (U r) := weights_sum U r

def horizontalLift (U : Frame n) (r : Fin n) (v : Row n) :=
  dual U r (lower (U r) v)

theorem lift_eq (hv : dot v (U r) = 0) : push U r (horizontalLift U r v) = v := by
  rw [horizontalLift,push_dual,sharp_lower (on U r) hv]


theorem tangent (U : Frame n) (r : Fin n) (a : Tangent U) :
    dot (push U r a) (U r) = 0 := by
  let L := lower (U r) (U r)
  have he (v : Row n) : L v = dot v (U r) := by
    change Metric.metric speed (U r) (U r) v = _
    rw [Metric.metric,Metric.dot_comm (U r) v,Metric.dot_comm (U r) (Complex.I • U r),
      Metric.dot_hopf,mul_zero,zero_mul,add_zero]
  have H : dual U r L = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [dual_inner,push_dual,he]
    exact Metric.sharp_tangent _ (on U r) _
  rw [← he,← dual_inner,H,inner_zero_left]

def Orthogonal (U : Frame n) (r : Fin n) (a : Tangent U) :=
  ∀ c : Tangent U, push U r c = 0 → inner ℝ a c = 0

theorem orthogonal (U : Frame n) (r : Fin n) (v : Row n) :
    Orthogonal U r (horizontalLift U r v) := by
  intro c hc
  rw [horizontalLift,dual_inner,hc,map_zero]

theorem lift_push {a : Tangent U} (h : Orthogonal U r a) :
    horizontalLift U r (push U r a) = a := by
  let b := horizontalLift U r (push U r a)
  have E : push U r (b-a) = 0 := by rw [map_sub,show push U r b = _ from lift_eq (tangent U r a),sub_self]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left,orthogonal U r _ _ E,h _ E,sub_zero]

theorem submersion (U : Frame n) (r : Fin n) :
    range (push U r) = {v | dot v (U r) = 0} ∧
    ∀ a c, Orthogonal U r a → Orthogonal U r c →
      Metric.metric speed (U r) (push U r a) (push U r c) = inner ℝ a c := by
  refine ⟨Set.ext fun v => ⟨?_,fun hv => ⟨_,lift_eq hv⟩⟩,?_⟩
  · rintro ⟨a,rfl⟩
    exact tangent U r a
  · intro a c ha _
    rw [← lower_apply,← dual_inner]
    exact congrArg (fun x => inner ℝ x c) (lift_push ha)

end FlagAreas.Hopf
