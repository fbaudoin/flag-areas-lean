module

public import FlagAreas.Variation.Mixed
public import FlagAreas.Variation.Flag

/-! Measured covariations of affine coordinates with the stochastic areas. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Variation

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n} {r : Fin n}
    {s t T : ℝ} {M : Mesh T} [IsProbabilityMeasure P]


open Polar
variable (r k l j : Fin n) (L : Probe)

theorem cross_energy (V : Frame n) (hv : InChart V r) :
    energy horizontalDir (ratioField r k l L) (angleField r j) V =
      L (Joint.cross r (ratios r V) j (k,l)) := by
  have ha (a b : Fin n) : velocity (angleField r j) V (horizontalDir a b) =
      Joint.angleSpeed V r (horizontalDir a b) j :=
    vel (standard_horizontal n) _ _ _ _
      (fun H => (entry (V r) j H / V r j).im) (by simp) rfl
  have he (a b : Fin n) : velocity (ratioField r k l L) V (horizontalDir a b) =
      L (affineNoise V r k l a b) := by
    have H := (ratio_jet r k l L (standard_horizontal n) V hv a b).velocity.unique
      (ratio_direction r k l L (standard_horizontal n) V hv a b).velocity
    rw [H,ratio_field]
  rw [← Joint.cross_sum V r hv]
  simp only [energy,ha,he,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,
    chartSpeed,smul_eq_mul,mul_comm]

theorem real_cross (p : ContinuousFrame P ℱ U) (hp : MatrixProblem horizontalDir P ℱ U)
    (hi : Inside P U r) :
    RealBracket P (fun t x => L (coord r k l U t x))
      (fun t x => wind (rowPath U r) t x j)
      (fun t x => L (Joint.cross r (ratios r (U t x)) j (k,l))) := by
  intro T ht M
  have mx (s : ℝ) (hs : 0 ≤ s) : Measurable (observe (ratio r k l L) U s) := by
    have H := Normal.observed p hs
    exact L.continuous.measurable.comp
      (((continuous_subtypeVal.matrix_elem k l).measurable.comp H).div
       ((continuous_subtypeVal.matrix_elem r l).measurable.comp H))
  have ma (s : ℝ) (_ : 0 ≤ s) : Measurable (fun x => wind (rowPath U r) s x j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).measurable.comp (Mixture.wind_meas p r s)
  have hd := standard_horizontal n
  have H := mixed_steps p ht (arg_local r j) mx ma (angle_steps r j p hi ht M)
    (mixed_limit p hp hi (ratio_smooth r k l L) (arg_local r j)
      (ratioField_smooth r k l L) (angle_smooth r j) (ratio_jet r k l L hd)
      (arg_jet r j hd) ht M)
  refine TendstoInMeasure.congr (fun _ => .rfl) ?_ H
  filter_upwards [hi] with x hx
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le ht] at hs
  exact cross_energy r k l j L _ (hx s hs.1)


theorem real_flag_cross (hn : 2 ≤ n) {A : ℝ → Ω → State n} (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r)
    (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ x ∂P, ContinuousOn (fun t => A t x) (Ici 0)) :
    RealBracket P (fun t x => L (coordinates X r t x (k,l))) (fun t x => A t x j)
      (fun t x => L (Joint.cross r (coordinates X r t x) j (k,l))) := by
  obtain ⟨a,h⟩ := Immersion.reconstruct hn p hi
  let U := Immersion.recovered a r X
  have K : Inside P U r := h.projection.mono fun _ hx t ht => (hx t ht).1
  apply (real_cross r k l j L h.cont h.problem K).replace
  filter_upwards [h.projection,h.identify p (p.random_affine hi) s c] with x hx ha t ht
  have e : coordinates X r t x = ratios r (U t x) := by
    funext y
    rw [coordinates,flagCoordinates,← (hx t ht).2.1,Geometry.projection,flag_chart]
    rfl
  rw [e,ha t ht]
  exact ⟨rfl,rfl,rfl⟩

theorem cross_cont : Continuous (fun z : AffineSpace n => Joint.cross r z j (k,l)) := by
  simp only [Joint.cross,Joint.radius]
  split_ifs <;> fun_prop

theorem flag_cross (hn : 2 ≤ n) {A : ℝ → Ω → State n} (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r)
    (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ x ∂P, ContinuousOn (fun t => A t x) (Ici 0))
    (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (bracket direct direct (fun t x => coordinates X r t x (k,l))
      (fun t x => (A t x j : ℂ)) M) atTop
      (fun x => ∫ t in (0:ℝ)..T, Joint.cross r (coordinates X r t x) j (k,l)) := by
  have H (F : Probe) : TendstoInMeasure P (fun N x => F (bracket direct direct
      (fun t x => coordinates X r t x (k,l)) (fun t x => (A t x j : ℂ)) M N x)) atTop
      (fun x => F (∫ t in (0:ℝ)..T, Joint.cross r (coordinates X r t x) j (k,l))) := by
    refine TendstoInMeasure.congr (fun N => .of_forall fun x => ?_) ?_
      (real_flag_cross r k l j F hn p hi s c T ht M)
    · simp only [Stratonovich.bracket,bracket,direct,ContinuousLinearMap.id_apply,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.ofReal_sub,mul_comm _ (Complex.ofReal _),← Complex.real_smul,
        map_smul,map_sub,smul_eq_mul,mul_comm]
    filter_upwards [(p.random_affine hi).paths] with x hx
    have hc : ContinuousOn (fun t => Joint.cross r (coordinates X r t x) j (k,l)) (uIcc 0 T) := by
      rw [uIcc_of_le ht]
      exact (cross_cont r k l j).comp_continuousOn (hx.mono Icc_subset_Ici_self)
    exact F.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume))
  exact Algebra.components (H Complex.reCLM) (H Complex.imCLM)

end FlagAreas.Variation
