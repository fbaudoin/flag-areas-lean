module

public import FlagAreas.Atlas.Dimension
public import FlagAreas.Atlas.Tests
public import FlagAreas.Normal.Gradient

/-! Horizontal velocities in centered coordinates. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Atlas

variable {n : ℕ} {A B : Mat n}

open FlagAreas.Normal
variable {U V : Frame n} {W : FullFlag n} {x : Space n}

open scoped Manifold
variable {f : FullFlag n → ℂ}


theorem lift_deriv (n : ℕ) :
    HasFDerivAt lift (model n).subtypeL (0 : Space n) := by
  have H := ((straighten_smooth n).contDiffAt.hasStrictFDerivAt
    (straighten_deriv n) (by simp)).to_localInverse.hasFDerivAt
  rw [straighten_zero] at H
  exact (H.comp (0 : Space n) (model n).subtypeL.hasFDerivAt).const_add 1

theorem read_lift (hx : x ∈ domain n) : read (lift x) = x := by
  rw [← frame_eq hx,← read_flag,coord_frame hx]

theorem read_one (n : ℕ) : ContDiffAt ℝ ω read (1 : Mat n) :=
  read_smooth (V := (1 : Frame n)) (base_one n).1.1

theorem read_deriv (x : Space n) : fderiv ℝ read (1 : Mat n) (x : Mat n) = x := by
  have H : HasFDerivAt read (fderiv ℝ read (1:Mat n)) (lift (0 : Space n)) := by
    rw [lift_zero]
    exact ((read_one n).differentiableAt (by simp)).hasFDerivAt
  have H' := lift_deriv n
  have G := H.comp (0 : Space n) (show HasFDerivAt lift (model n).subtypeL 0 from H')
  have E : read ∘ lift =ᶠ[𝓝 (0 : Space n)] id := by
    filter_upwards [isOpen_interior.mem_nhds (domain_zero n)] with y hy using read_lift hy
  exact DFunLike.congr_fun (G.unique ((hasFDerivAt_id (𝕜 := ℝ) 0).congr_of_eventuallyEq E)) x

theorem centered_curve (U : Frame n) (x : Space n) :
    HasDerivAt (fun t => localChart U (curve U (skew_val x) t)) x 0 := by
  let X := (x : Mat n)
  have he (t : ℝ) : localChart U (curve U (skew_val x) t) = read (flow 1 X t) := by
    rw [curve,← ambient_flag,ambient]
    change read ((↑U⁻¹ : Mat n) * flow U X t) = _
    rw [flow,flow,← mul_assoc,← show ((U⁻¹ * U : Frame n) : Mat n) =
      (↑U⁻¹ : Mat n) * (U : Mat n) from rfl,inv_mul_cancel]
  simp_rw [he]
  have H := flow_deriv (1 : Frame n) X 0
  rw [flow_zero,show ((1 : Frame n) : Mat n) = 1 from rfl,one_mul] at H
  have G := ((read_one n).differentiableAt (by simp)).hasFDerivAt
  have he' : flow (1 : Frame n) X 0 = 1 := flow_zero _ _
  rw [← he'] at G
  have F := G.comp_hasDerivAt 0 H
  unfold X at F
  erw [show flow (1 : Frame n) (x : Mat n) 0 = 1 from he',read_deriv x] at F
  exact F


theorem in_chart (h : Smooth f) (U : Frame n) (x : Space n) :
    fderiv ℝ (fun y => f (flag (U * frame y))) 0 x =
      along (x : Mat n) h.extensor U := by
  let g (y : Space n) := (U : Mat n) * lift y
  have H := (lift_deriv n).const_mul (U : Mat n)
  have he : g 0 = (U : Mat n) := by simp [g]
  have F := (h.regular.differentiable (by norm_num) (g 0)).hasFDerivAt.comp 0 H
  have E : (fun y => f (flag (U * frame y))) =ᶠ[𝓝 (0 : Space n)] h.extensor ∘ g := by
    filter_upwards [isOpen_interior.mem_nhds (domain_zero n)] with y hy
    unfold g
    rw [← h.eval,Function.comp_apply,← frame_eq hy]
    rfl
  rw [E.fderiv_eq,(show fderiv ℝ (h.extensor ∘ g) 0 = _ from F.fderiv),he]
  rfl



/-- The manifold differential in the preferred frame is the horizontal derivative. -/
theorem differential (h : Smooth f) (W : FullFlag n) (x : Space n) :
    tangentSpaceCastModel 𝓘(ℝ, ℂ) (f W)
      (mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, ℂ) f W
        ((tangentSpaceCastModel 𝓘(ℝ, Space n) W).symm x)) =
    along (x : Mat n) h.extensor (rep W) := by
  rw [mfderiv,ite_eq_left ((intrinsic h).mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply,
    modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  change fderiv ℝ (fun y => f (flag (rep W * frame y))) (chartAt (Space n) W W) x = _
  rw [preferred_zero,in_chart h]


abbrev Tangent (W : FullFlag n) := TangentSpace 𝓘(ℝ, Space n) W

def body (W : FullFlag n) := tangentSpaceCastModel 𝓘(ℝ, Space n) W

def pairing (W : FullFlag n) (v w : Tangent W) :=
  metric (body W v : Mat n) (body W w : Mat n)

theorem pairing_sum (W : FullFlag n) (v w : Tangent W) :
    pairing W v w = ∑ p, parameters n (body W v) p * parameters n (body W w) p :=
  metric_parameters _ _

theorem pairing_pos (W : FullFlag n) {v : Tangent W} (h : v ≠ 0) : 0 < pairing W v v := by
  rw [pairing_sum]
  have H := (map_ne_zero_iff (parameters n) (parameters n).injective).mpr
    ((map_ne_zero_iff (body W) (body W).injective).mpr h)
  obtain ⟨p,hp⟩ := Function.ne_iff.mp H
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨p,Finset.mem_univ _,mul_self_pos.mpr hp⟩

variable {u v : FullFlag n → ℝ}

def grad (h : Smooth (fun W => (u W : ℂ))) (W : FullFlag n) : Tangent W :=
  (body W).symm ⟨gradient h (rep W),horizontal h (rep W)⟩

theorem gradient_dual (h : Smooth (fun W => (u W : ℂ))) (W : FullFlag n) (w : Tangent W) :
    tangentSpaceCastModel 𝓘(ℝ, ℂ) (u W : ℂ)
      (mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, ℂ) (fun W => (u W : ℂ)) W w) =
    (pairing W (grad h W) w : ℂ) := by
  have H := differential h W (body W w)
  rw [along_real h _ (skew_val _)] at H
  unfold pairing grad
  rw [ContinuousLinearEquiv.apply_symm_apply]
  unfold body at *
  rw [ContinuousLinearEquiv.symm_apply_apply] at H
  exact H

theorem energy (h : Smooth (fun W => (u W : ℂ))) (k : Smooth (fun W => (v W : ℂ)))
    (W : FullFlag n) : h.energy k W = (pairing W (grad h W) (grad k W) : ℂ) := by
  unfold pairing grad
  rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
  simpa only [flag_rep] using energy_metric h k (rep W)

theorem green (h : Smooth (fun W => (u W : ℂ))) (k : Smooth (fun W => (v W : ℂ))) :
    (∫ W, (u W : ℂ) * k.laplacian W ∂Normal.volume n) =
      -(∫ W, (pairing W (grad h W) (grad k W) : ℂ) ∂Normal.volume n) := by
  simp_rw [h.integration_by_parts k,energy h k]

end FlagAreas.Atlas
