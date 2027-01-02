module

public import FlagAreas.Unitary.Distance
public import FlagAreas.Unitary.Submersion

/-! The projection decreases lengths and is one-Lipschitz in the two length metrics. -/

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

attribute [local instance high] lengthMetric lengthPseudo lengthEDist
attribute [local instance] lengthSpace

open scoped FlagAreas.Riemann
attribute [local instance] Riemann.tanNormable
local notation "K" => 𝓘(ℝ, Atlas.Space n)

theorem pythagoras (U : Frame n) (v : Tangent U) :
    ‖v‖ ^ 2 = ‖projectT U v‖ ^ 2 + ‖v - inverseH U (projectT U v)‖ ^ 2 := by
  let w := inverseH U (projectT U v)
  have he : projectT U (v - w) = 0 := by simp [w]
  have H := (normal_iff U w).mpr (inverseH_horizontal U _) (v - w) he
  have E : inner ℝ w w = inner ℝ (projectT U v) (projectT U v) := lift_inner U _ _
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  change inner ℝ v v = _ + inner ℝ (v - w) (v - w)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm w v]
  rw [inner_sub_right] at H
  linarith

theorem norm_projectT (U : Frame n) (v : Tangent U) : ‖projectT U v‖ ≤ ‖v‖ := by
  nlinarith [pythagoras U v,sq_nonneg ‖v - inverseH U (projectT U v)‖,norm_nonneg v]


theorem projected_length {γ : ℝ → Frame n} {a b : ℝ}
    (h : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) :
    pathELength K (flag ∘ γ) a b ≤ pathELength I γ a b := by
  rw [pathELength_eq_lintegral_mfderiv_Ioo,pathELength_eq_lintegral_mfderiv_Ioo]
  apply setLIntegral_mono' measurableSet_Ioo
  intro t ht
  have hm := (h t (Ioo_subset_Icc_self ht)).contMDiffAt (Icc_mem_nhds ht.1 ht.2)
  rw [mfderiv_comp_apply t ((analytic_flag n).mdifferentiableAt (by simp))
    (hm.mdifferentiableAt (by simp))]
  rw [eNorm_eq_nnNorm,eNorm_eq_nnNorm,ENNReal.coe_le_coe]
  exact norm_projectT (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)

theorem distance_le (U V : Frame n) :
    riemannianEDist K (flag U) (flag V) ≤ riemannianEDist I U V := by
  by_contra! h
  obtain ⟨γ,h0,h1,hγ,hl⟩ := exists_lt_of_riemannianEDist_lt h
  have H : ContMDiffOn 𝓘(ℝ, ℝ) K 1 (flag ∘ γ) (Icc 0 1) :=
    ((analytic_flag n).of_le (by simp)).comp_contMDiffOn hγ
  have G := riemannianEDist_le_pathELength H (congrArg flag h0) (congrArg flag h1) zero_le_one
  exact hl.not_ge (G.trans (projected_length hγ))

end FlagAreas.Unitary
