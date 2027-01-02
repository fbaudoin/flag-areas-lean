module

public import FlagAreas.BergerMetric.Action

/-! Rotations are isometries of the Riemannian length distance. -/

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

open scoped FlagAreas.Normal
open FlagAreas.Normal (rightIso)
attribute [local instance] tanNormable

open MeasureTheory Manifold
open scoped ENNReal

theorem continuousBundle (n : ℕ) [NeZero n] (hb : b ≠ 0) :
    letI := bundle n hb
    IsContinuousRiemannianBundle (Model n) (fun x : Sphere n => Tangent x) :=
  letI := bundle n hb
  ⟨form b,(berger n hb).contMDiff.continuous,fun _ _ _ => rfl⟩

@[instance_reducible] def lengthMetric (n : ℕ) [NeZero n] (hb : b ≠ 0) :
    EMetricSpace (Sphere n) :=
  letI := bundle n hb
  letI := continuousBundle n hb
  EMetricSpace.ofRiemannianMetric 𝓘(ℝ, Model n) (Sphere n)

theorem lengths (hb : b ≠ 0) (V : Frame n) {γ : ℝ → Sphere n} {s t : ℝ}
    (h : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc s t)) :
    letI := bundle n hb
    pathELength I (rotate V ∘ γ) s t = pathELength I γ s t := by
  let := bundle n hb
  rw [pathELength_eq_lintegral_mfderiv_Ioo,pathELength_eq_lintegral_mfderiv_Ioo]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have hm := (h u (Ioo_subset_Icc_self hu)).contMDiffAt (Icc_mem_nhds hu.1 hu.2)
  dsimp only
  rw [mfderiv_comp_apply u ((rotate_smooth V).mdifferentiableAt (by simp))
    (hm.mdifferentiableAt (by simp))]
  rw [eNorm_eq_nnNorm,eNorm_eq_nnNorm,ENNReal.coe_inj]
  apply NNReal.coe_injective
  exact norm_rotate hb V (γ u) (mfderiv 𝓘(ℝ, ℝ) I γ u 1)


theorem contract (hb : b ≠ 0) (V : Frame n) (x y : Sphere n) :
    letI := bundle n hb
    riemannianEDist I (rotate V x) (rotate V y) ≤ riemannianEDist I x y := by
  let := bundle n hb
  by_contra! h
  obtain ⟨γ,h0,h1,hγ,hl⟩ := exists_lt_of_riemannianEDist_lt h
  have H : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (rotate V ∘ γ) (Icc 0 1) :=
    ((rotate_smooth V).of_le (by simp)).comp_contMDiffOn hγ
  have G := riemannianEDist_le_pathELength H (congrArg (rotate V) h0) (congrArg (rotate V) h1)
    zero_le_one
  rw [lengths hb V hγ] at G
  exact hl.not_ge G

theorem isometry (hb : b ≠ 0) (V : Frame n) :
    letI := lengthMetric n hb
    letI := (lengthMetric n hb).toPseudoEMetricSpace
    letI := (lengthMetric n hb).toPseudoEMetricSpace.toEDist
    Isometry (rotate V) := by
  let := bundle n hb
  intro x y
  have H := contract hb V⁻¹ (rotate V x) (rotate V y)
  rw [inverse,inverse] at H
  exact le_antisymm (contract hb V x y) H

end FlagAreas.BergerMetric
