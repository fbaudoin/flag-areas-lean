module

public import FlagAreas.Unitary.Group

/-! Left trivialization of tangent spaces and the differential of the matrix inclusion. -/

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


abbrev Tangent (U : Frame n) := TangentSpace I U
def body (U : Frame n) := tangentSpaceCastModel I U
def velocity (U : Frame n) : Tangent U →L[ℝ] Mat n :=
  (tangentSpaceCastModel J (matrix U)).toContinuousLinearMap.comp (mfderiv I J matrix U)

theorem velocity_eq (U : Frame n) (v : Tangent U) :
    velocity U v = (U : Mat n) * (body U v : Mat n) := by
  rw [velocity,ContinuousLinearMap.comp_apply,mfderiv,
    ite_eq_left ((analytic_matrix n).mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply,
    modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  change fderiv ℝ (fun y => matrix (U * frame y)) (localChart U U) (body U v) = _
  rw [center_zero,(agree U).fderiv_eq,((lift_deriv n).const_mul (U : Mat n)).fderiv]
  rfl

theorem velocity_injective (U : Frame n) : Function.Injective (velocity U) := by
  intro v w h
  rw [velocity_eq,velocity_eq] at h
  have H := congrArg (fun A => (U : Mat n)ᴴ * A) h
  have hu : (U : Mat n)ᴴ * U = 1 := U.property.1
  simp only [← mul_assoc,hu,one_mul] at H
  exact (body U).injective (Subtype.ext H)

def pairing (U : Frame n) (v w : Tangent U) :=
  metric (body U v : Mat n) (body U w : Mat n)

theorem ambient_pair (U : Frame n) (v w : Tangent U) :
    ((velocity U v)ᴴ * velocity U w).trace.re / 2 = pairing U v w := by
  have hu : (U : Mat n)ᴴ * U = 1 := U.property.1
  rw [velocity_eq,velocity_eq,conjTranspose_mul,mul_assoc,← mul_assoc (U : Mat n)ᴴ,
    hu,one_mul,show (body U v : Mat n)ᴴ = -(body U v : Mat n) from skew_val _,neg_mul,
    trace_neg,Complex.neg_re]
  rfl

def coefficients (n : ℕ) : Lie n ≃ₗ[ℝ] (Fin n × Fin n → ℝ) where
  toFun x p := metric (x : Mat n) (direction p.1 p.2)
  invFun a := ⟨combine (fun i j => a (i,j)),combine_skew _⟩
  left_inv x := Subtype.ext (expansion (skew_val x))
  right_inv a := funext fun p => metric_combine_direction (fun i j => a (i,j)) p.1 p.2
  map_add' x y := by
    funext p
    simp [metric,Matrix.add_mul]
    ring
  map_smul' c x := by
    funext p
    simp [metric]
    ring

theorem dimension (n : ℕ) : Module.finrank ℝ (Lie n) = n^2 := by
  rw [(coefficients n).finrank_eq,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,sq]

def components (U : Frame n) : Tangent U ≃L[ℝ] (Fin n × Fin n → ℝ) :=
  (body U).trans (coefficients n).toContinuousLinearEquiv

theorem pairing_sum (U : Frame n) (v w : Tangent U) :
    pairing U v w = ∑ p, components U v p * components U w p := by
  unfold pairing
  conv_lhs => lhs;rw [← expansion (skew_val (body U v))]
  rw [metric_combine,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change _ = metric _ _ * metric (body U w : Mat n) (direction i j)
  unfold metric
  rw [Matrix.trace_mul_comm (direction i j)]
  rfl

theorem positive (U : Frame n) (v : Tangent U) (hv : v ≠ 0) : 0 < pairing U v v := by
  rw [pairing_sum]
  have H := (map_ne_zero_iff (components U) (components U).injective).mpr hv
  obtain ⟨p,hp⟩ := Function.ne_iff.mp H
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨p,Finset.mem_univ _,mul_self_pos.mpr hp⟩

end FlagAreas.Unitary
