module

public import FlagAreas.Riemann.Upper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-! A chart is Lipschitz on a small ball. The integral comparison uses the
method of Geometry/Manifold/Riemannian/Basic.lean in mathlib (S. Gouëzel,
Apache 2.0), applied to paths between arbitrary points in the ball. -/

open Filter Topology Set Bundle Manifold Metric MeasureTheory
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace FlagAreas.Riemann

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M]

local notation "I" => 𝓘(ℝ, E)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace


set_option backward.isDefEq.respectTransparency false in
omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] in
theorem chart_length (x : M) (γ : ℝ → M) (hs : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (C : ℝ≥0) (h : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ (chartAt E x).source ∧
      ‖mfderiv I I (extChartAt I x) (γ t)‖ₑ < C) :
    edist (extChartAt I x (γ 0)) (extChartAt I x (γ 1)) ≤ C * pathELength I γ 0 1 := by
  let f := extChartAt I x ∘ γ
  have H : ContMDiffOn 𝓘(ℝ, ℝ) I 1 f (Icc 0 1) :=
    contMDiffOn_extChartAt.comp (I' := I) (t := (chartAt E x).source)
      hs.contMDiffOn fun t ht => (h t ht).1
  rw [edist_comm,eDist_eq_eNorm_sub]
  apply le_trans (eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc
    (contMDiffOn_iff_contDiffOn.mp H) zero_le_one)
  rw [pathELength_eq_lintegral_mfderivWithin_Icc,← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have G : mfderivWithin 𝓘(ℝ, ℝ) I f (Icc 0 1) t =
      (mfderiv I I (extChartAt I x) (γ t)) ∘L (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t) := by
    apply mfderiv_comp_mfderivWithin
    · exact mdifferentiableAt_extChartAt (h t ht).1
    · exact (hs.mdifferentiable one_ne_zero).mdifferentiableOn _ ht
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one _ ht
  have G' : mfderivWithin 𝓘(ℝ, ℝ) I f (Icc 0 1) t 1 =
      (mfderiv I I (extChartAt I x) (γ t)) (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t 1) :=
    congr($G 1)
  have he : ‖derivWithin f (Icc 0 1) t‖ₑ = ‖mfderivWithin 𝓘(ℝ, ℝ) I f (Icc 0 1) t 1‖ₑ := by
    rw [← fderivWithin_derivWithin,mfderivWithin_eq_fderivWithin];rfl
  rw [he,G']
  exact (ContinuousLinearMap.le_opENorm _ _).trans
    (mul_le_mul_left ((h t ht).2.le) _)



set_option backward.isDefEq.respectTransparency false in
theorem chart_lipschitz (x : M) :
    ∃ s ∈ 𝓝 x, ∃ C : ℝ≥0, LipschitzOnWith C (extChartAt I x) s := by
  obtain ⟨C,hC,H⟩ := eventually_eNorm_mfderiv_extChartAt_lt I x
  obtain ⟨r,hr,hr'⟩ := EMetric.mem_nhds_iff.mp (inter_mem (chart_source_mem_nhds E x) H)
  obtain ⟨δ,hd,hδ⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧ δ + δ + δ < r := by
    have hc : Continuous (fun z : ℝ≥0∞ => z + z + z) := by fun_prop
    have he := hc.continuousWithinAt (x := 0) (s := Ioi 0)
    have hp : ∀ᶠ z in 𝓝[>] (0:ℝ≥0∞), 0 < z := self_mem_nhdsWithin
    exact (hp.and (he.eventually (gt_mem_nhds (by simpa using hr)))).exists
  refine ⟨eball x δ,eball_mem_nhds _ hd,C,?_⟩
  intro u hu v hv
  by_contra! h
  have huv : edist u v < δ + δ :=
    (edist_triangle u x v).trans_lt (ENNReal.add_lt_add hu (by rwa [edist_comm]))
  have hdiv : edist u v < edist (extChartAt I x u) (extChartAt I x v) / C := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity)) (Or.inl ENNReal.coe_ne_top),mul_comm]
    exact h
  have he := lt_min huv hdiv
  rw [IsRiemannianManifold.out («I» := I)] at he
  obtain ⟨γ,h0,h1,hs,hg,_⟩ := exists_lt_locally_constant_of_riemannianEDist_lt he zero_lt_one
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ eball x r := by
    have G := riemannianEDist_le_pathELength hs.contMDiffOn h0 (rfl : γ t = γ t) ht.1
    rw [← IsRiemannianManifold.out] at G
    have hd' := (G.trans (pathELength_mono le_rfl ht.2)).trans_lt (lt_min_iff.mp hg).1
    apply (edist_triangle (γ t) u x).trans_lt
    rw [edist_comm (γ t)]
    exact (ENNReal.add_lt_add hd' hu).trans hδ
  have G := chart_length x γ hs C (fun t ht => hr' (hb t ht))
  rw [h0,h1] at G
  have hf := (lt_min_iff.mp hg).2
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity)) (Or.inl ENNReal.coe_ne_top),mul_comm] at hf
  exact hf.not_ge G

end FlagAreas.Riemann
