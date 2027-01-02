module

public import FlagAreas.Unitary.Invariant

/-! The length distance of the bi-invariant frame metric. -/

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

open Bundle MeasureTheory Manifold
open scoped ENNReal
attribute [local instance] tanNormable

def left (U V : Frame n) := U * V

theorem translate_smooth (U : Frame n) : ContMDiff I I ω (left U) :=
  contMDiff_const.mul contMDiff_id

theorem invariant (U V : Frame n) (v w : Tangent V) :
    inner ℝ (mfderiv I I (left U) V v) (mfderiv I I (left U) V w) = inner ℝ v w :=
  left_invariant _ _ _ _

theorem norm_act (U : Frame n) (W : Frame n) (v : Tangent W) :
    ‖mfderiv I I (left U) W v‖ = ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq,invariant,
    real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem lengths (U : Frame n) {γ : ℝ → Frame n} {a b : ℝ}
    (h : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) :
    pathELength I (left U ∘ γ) a b = pathELength I γ a b := by
  rw [pathELength_eq_lintegral_mfderiv_Ioo,pathELength_eq_lintegral_mfderiv_Ioo]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hm := (h t (Ioo_subset_Icc_self ht)).contMDiffAt (Icc_mem_nhds ht.1 ht.2)
  dsimp only
  rw [mfderiv_comp_apply t ((translate_smooth U).mdifferentiableAt (by simp))
    (hm.mdifferentiableAt (by simp))]
  rw [eNorm_eq_nnNorm,eNorm_eq_nnNorm,ENNReal.coe_inj]
  apply NNReal.coe_injective
  exact norm_act U (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)

@[instance_reducible] def lengthMetric (n : ℕ) : EMetricSpace (Frame n) :=
  EMetricSpace.ofRiemannianMetric 𝓘(ℝ, Lie n) (Frame n)

attribute [local instance high] lengthMetric
local instance (priority := high) lengthPseudo (n : ℕ) : PseudoEMetricSpace (Frame n) :=
  (lengthMetric n).toPseudoEMetricSpace
local instance (priority := high) lengthEDist (n : ℕ) : EDist (Frame n) :=
  (lengthPseudo n).toEDist

local instance lengthSpace (n : ℕ) :
    IsRiemannianManifold 𝓘(ℝ, Lie n) (Frame n) :=
  ⟨fun _ _ => rfl⟩

theorem contract (U : Frame n) (W Y : Frame n) :
    edist (left U W) (left U Y) ≤ edist W Y := by
  rw [IsRiemannianManifold.out («I» := I),IsRiemannianManifold.out («I» := I)]
  by_contra! h
  obtain ⟨γ,h0,h1,hγ,hl⟩ := exists_lt_of_riemannianEDist_lt h
  have H : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (left U ∘ γ) (Icc 0 1) :=
    ((translate_smooth U).of_le (by simp)).comp_contMDiffOn hγ
  have G := riemannianEDist_le_pathELength H (congrArg (left U) h0) (congrArg (left U) h1)
    zero_le_one
  rw [lengths U hγ] at G
  exact hl.not_ge G

theorem isometry (U : Frame n) : Isometry (left U) := by
  intro W Y
  exact le_antisymm (contract U W Y) (by simpa only [left,inv_mul_cancel_left] using contract U⁻¹ (left U W) (left U Y))

end FlagAreas.Unitary
