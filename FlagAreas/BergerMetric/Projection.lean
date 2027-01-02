module

public import FlagAreas.BergerMetric.Tangent
public import FlagAreas.Hopf.Fiber

/-! The manifold differential of the analytic row projection. -/

open Filter Topology Set FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff Manifold RealInnerProductSpace

@[expose] public noncomputable section

namespace FlagAreas.BergerMetric

open Surface (E Sphere row)
open FlagAreas.Metric (dot)
variable {n : ℕ} [NeZero n] {b : ℝ}


local notation "I" => 𝓘(ℝ, Model n)
local notation "J" => 𝓘(ℝ, E n)

open Bundle ContinuousLinearMap

open scoped FlagAreas.Unitary FlagAreas.Normal FlagAreas.Atlas
attribute [local instance high] Riemann.matrixTopology
attribute [local instance] Unitary.tanNormable
local notation "K" => 𝓘(ℝ, Unitary.Lie n)


omit [NeZero n] in
theorem toSphere {v : Row n} (h : Berger.OnSphere v) :
    (coords n).symm v ∈ Sphere n := by
  rw [Surface.Sphere,Metric.mem_sphere,dist_zero_right]
  have H := real_inner ((coords n).symm v) ((coords n).symm v)
  have he : row ((coords n).symm v) = v := (coords n).apply_symm_apply _
  rw [real_inner_self_eq_norm_sq,he,Metric.dot_self,h] at H
  nlinarith [norm_nonneg ((coords n).symm v)]

def project (r : Fin n) (U : Frame n) : Sphere n :=
  ⟨(coords n).symm (U r),toSphere (Hopf.on U r)⟩

omit [NeZero n] in
@[simp] theorem project_row (r : Fin n) (U : Frame n) :
    row (project r U).val = U r := (coords n).apply_symm_apply _

def rowMap (r : Fin n) : Mat n →L[ℝ] E n :=
  (coords n).symm.toContinuousLinearMap.comp (LinearMap.toContinuousLinearMap
    (show Mat n →ₗ[ℝ] Row n from
      { toFun := fun A => A r
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }))

theorem project_smooth (r : Fin n) : ContMDiff K I ω (project r) := by
  have H : ContMDiff 𝓘(ℝ, Mat n) J ω (rowMap r) :=
    contMDiff_iff_contDiff.mpr (rowMap r).contDiff
  exact (H.comp (Unitary.analytic_matrix n)).codRestrict_sphere (n := 2*n-1)
    (fun U => toSphere (Hopf.on U r))

def push (r : Fin n) (U : Frame n) : Unitary.Tangent U →L[ℝ] Tangent (project r U) :=
  mfderiv K I (project r) U


theorem push_eq (r : Fin n) (U : Frame n) (a : Unitary.Tangent U) :
    velocity (project r U) (push r U a) = Hopf.push U r a := by
  have he : (fun z : Sphere n => (z : E n)) ∘ project r =
      rowMap r ∘ Unitary.matrix := rfl
  have hg : ContMDiff 𝓘(ℝ, Mat n) J ω (rowMap r) :=
    contMDiff_iff_contDiff.mpr (rowMap r).contDiff
  have hi : ContMDiff I J ω (fun z : Sphere n => (z : E n)) := contMDiff_coe_sphere
  have H := mfderiv_comp_apply U (hi.mdifferentiableAt (by simp))
    ((project_smooth r).mdifferentiableAt (by simp)) a
  rw [he,mfderiv_comp_apply U (hg.mdifferentiableAt (by simp))
    ((Unitary.analytic_matrix n).mdifferentiableAt (by simp)),mfderiv_eq_fderiv,
    (rowMap r).hasFDerivAt.fderiv] at H
  have G : mvfderiv I (fun z : Sphere n => (z : E n)) (project r U) (push r U a) =
      (coords n).symm (Hopf.push U r a) := H.symm
  rw [velocity,ContinuousLinearMap.comp_apply,G,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

theorem surjective (r : Fin n) (U : Frame n) : Function.Surjective (push r U) := by
  intro v
  have H := (tangent_iff (project r U) _).mp ⟨v,rfl⟩
  rw [project_row] at H
  refine ⟨Hopf.horizontalLift U r (velocity (project r U) v),injective (project r U) ?_⟩
  rw [push_eq,Hopf.lift_eq H]

theorem kernel (r : Fin n) (U : Frame n) (a : Unitary.Tangent U) :
    push r U a = 0 ↔ Hopf.push U r a = 0 := by
  rw [← push_eq,map_eq_zero_iff _ (injective _)]

end FlagAreas.BergerMetric
