module

public import FlagAreas.Unitary.Tangent
public import FlagAreas.Riemann.Metric

/-! The smooth trace metric on unitary frames, induced by the matrix inclusion. -/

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

open Bundle ContinuousLinearMap

section
variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsNormableSpace ℝ E]

def pull (L : E →L[ℝ] Mat n) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((compL ℝ E (Mat n) ℝ).flip L).comp (((Riemann.product n).comp (Riemann.adjoint n).toContinuousLinearMap).comp L)

theorem pull_apply (L : E →L[ℝ] Mat n) (v w : E) :
    pull L v w = ((L v)ᴴ * L w).trace.re := rfl

end

theorem pull_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] : ContDiff ℝ ω (pull (E := E) (n := n)) := by
  unfold pull
  exact ((compL ℝ E (Mat n) ℝ).flip.contDiff).clm_comp
    (contDiff_const.clm_comp contDiff_id)

local instance tanNormable (W : Frame n) : IsNormableSpace ℝ (Tangent W) :=
  instIsNormableSpaceTangentSpace 𝓘(ℝ, Lie n) W

def form (W : Frame n) : Tangent W →L[ℝ] Tangent W →L[ℝ] ℝ :=
  (1/2:ℝ) • pull (velocity W)

theorem form_apply (W : Frame n) (v w : Tangent W) :
    form W v w = pairing W v w := by
  simp [form,pull_apply,inv_mul_eq_div,ambient_pair]

theorem form_symm (W : Frame n) (v w : Tangent W) :
    form W v w = form W w v := by
  rw [form_apply,form_apply,pairing_sum,pairing_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem form_pos (W : Frame n) (v : Tangent W) (hv : v ≠ 0) : 0 < form W v v :=
  (form_apply W v v).symm ▸ positive W v hv

theorem form_bounded (W : Frame n) :
    Bornology.IsVonNBounded ℝ {v : Tangent W | form W v v < 1} := by
  have H : Bornology.IsVonNBounded ℝ (Metric.closedBall (0 : Fin n × Fin n → ℝ) 1) :=
    (NormedSpace.isVonNBounded_iff ℝ).mpr Metric.isBounded_closedBall
  refine (H.image (components W).symm.toContinuousLinearMap).subset ?_
  intro v hv
  refine ⟨components W v,?_,(components W).symm_apply_apply v⟩
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h : form W v v < 1 := hv
  rw [form_apply,pairing_sum] at h
  have hh : ∑ p, components W v p * components W v p < 1 := h
  have hi := (Finset.single_le_sum (f := fun p => components W v p * components W v p)
    (fun p _ => mul_self_nonneg _) (Finset.mem_univ i)).trans hh.le
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith

def matrixField (W : Frame n) :=
  inTangentCoordinates I J id matrix (mfderiv I J matrix) W

theorem matrixField_smooth (W : Frame n) :
    ContMDiffAt I 𝓘(ℝ, Lie n →L[ℝ] Mat n) ∞ (matrixField W) W :=
  (analytic_matrix n W).mfderiv_const (by simp)

def coordinates (W V : Frame n) :=
  inCoordinates (Lie n) (TangentSpace I) (Lie n →L[ℝ] ℝ)
    (fun Y : Frame n => Tangent Y →L[ℝ] ℝ) W V W V (form V)

theorem coordinates_apply (W Y : Frame n)
    (hy : Y ∈ (trivializationAt (Lie n) (TangentSpace I) W).baseSet)
    (v w : Lie n) :
    coordinates W Y v w =
      form Y ((trivializationAt (Lie n) (TangentSpace I) W).symm Y v)
        ((trivializationAt (Lie n) (TangentSpace I) W).symm Y w) := by
  have ht : Y ∈ (trivializationAt ℝ (Bundle.Trivial (Frame n) ℝ) W).baseSet := by simp
  unfold coordinates
  erw [inCoordinates_apply_eq₂ (𝕜 := ℝ) hy hy ht,Trivialization.coe_linearMapAt]
  simp only [ite_eq_left ht]
  rfl

theorem coordinates_eq (W Y : Frame n)
    (hy : Y ∈ (trivializationAt (Lie n) (TangentSpace I) W).baseSet) :
    coordinates W Y = (1/2:ℝ) • pull (matrixField W Y) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [coordinates_apply W Y hy]
  simp [form,pull_apply,velocity,matrixField,inTangentCoordinates,inCoordinates]
  have he (z : Lie n) : (trivializationAt (Lie n) (TangentSpace I) W).symm Y z =
      (trivializationAt (Lie n) (TangentSpace I) W).symmL ℝ Y z :=
    (Trivialization.symmL_apply _ hy z).symm
  rw [he v,he w]
  rfl

abbrev Bil (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

theorem coordinates_smooth (W : Frame n) :
    ContMDiffAt I 𝓘(ℝ, Bil (Lie n)) ∞ (coordinates W) W := by
  have H : ContMDiffAt I 𝓘(ℝ, Bil (Lie n)) ∞
      (fun Y => pull (matrixField W Y)) W :=
    (contMDiff_iff_contDiff.mpr (pull_smooth.of_le (by simp))).contMDiffAt.comp W
      (matrixField_smooth W)
  have hs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun _ => (1/2:ℝ)) W := contMDiffAt_const
  refine (hs.smul H).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt (Lie n) (TangentSpace I) W).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt _ _ _)] with Y hY using coordinates_eq W Y hY

def normalMetric (n : ℕ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Lie n) ∞ (Lie n) (fun W : Frame n => Tangent W) :=
  Riemann.fromCoordinates form form_symm form_pos form_bounded coordinates_smooth

scoped instance normalBundle (n : ℕ) :
    RiemannianBundle (fun W : Frame n => Tangent W) :=
  ⟨(normalMetric n).toRiemannianMetric⟩

scoped instance smoothBundle (n : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Lie n) ∞ (Lie n) (fun W : Frame n => Tangent W) :=
  ⟨form,(normalMetric n).contMDiff,fun _ _ _ => rfl⟩

theorem inner_eq (W : Frame n) (v w : Tangent W) :
    inner ℝ v w = pairing W v w := form_apply W v w

scoped instance continuousBundle (n : ℕ) :
    IsContinuousRiemannianBundle (Lie n) (fun W : Frame n => Tangent W) :=
  ⟨form,(normalMetric n).contMDiff.continuous,fun _ _ _ => rfl⟩

end FlagAreas.Unitary
