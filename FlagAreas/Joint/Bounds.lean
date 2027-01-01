module

public import FlagAreas.Joint.Generator

/-! Regularity and support of the joint generator on compactly supported tests. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Joint

variable {n : ℕ}


open Wirtinger

variable (r : Fin n) {F : Space n → ℂ}

def sliceHessian (F : Space n → ℂ) (x : Space n) :=
  fderiv ℝ (fderiv ℝ (fun w => F (w,x.2))) x.1

theorem slice_cont (hf : ContDiff ℝ 2 F) : Continuous (sliceHessian F) := by
  let f (z : Space n × AffineSpace n) (w : AffineSpace n) := F (w,z.1.2)
  have he : ContDiff ℝ 2 (Function.uncurry f) :=
    hf.comp (contDiff_snd.prodMk (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)))
  have h : ContDiff ℝ 1 (fun z : Space n × AffineSpace n => fderiv ℝ (f z) z.2) :=
    he.fderiv contDiff_snd (by norm_num)
  let g (x : Space n) := fderiv ℝ (fun w => F (w,x.2))
  exact (ContDiff.fderiv (f := g) (n := 0) h contDiff_fst (by norm_num)).continuous

theorem affine_cont (hf : ContDiff ℝ 2 F) :
    Continuous (fun x : Space n => affineGenerator r (fun w => F (w,x.2)) x.1) := by
  have H := slice_cont hf
  unfold affineGenerator
  change Continuous (fun x : Space n => ∑ p, ∑ q, (pureCoeff x.1 p q * dz (firstZ (sliceHessian F x) p) q +
    conj (pureCoeff x.1 p q) * db (firstB (sliceHessian F x) p) q +
    2 * mixedCoeff r x.1 p q * db (firstZ (sliceHessian F x) p) q))
  refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ => ?_
  have hm : Continuous (fun z : AffineSpace n => mixedCoeff r z p q) := by
    unfold mixedCoeff
    split_ifs <;> fun_prop
  unfold pureCoeff dz db firstZ firstB
  fun_prop

theorem generator_cont (hf : ContDiff ℝ 2 F) :
    Continuous (Function.uncurry (generator r F)) := by
  have hH := (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hC (j : Fin n) : Continuous (fun z => cross r z j) := by
    apply continuous_pi
    intro p
    unfold cross radius
    split_ifs <;> fun_prop
  have hA (j k : Fin n) : Continuous (fun z => angleCov r z j k) := by
    unfold angleCov radius
    split_ifs <;> fun_prop
  unfold Function.uncurry generator
  refine ((affine_cont r hf).add ?_).add ?_
  · refine Continuous.div_const (continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => ?_) _
    exact ((hA j k).comp continuous_fst).ofReal.mul
      ((hH.clm_apply continuous_const).clm_apply continuous_const)
  · exact continuous_finsetSum _ fun j _ => (hH.clm_apply
      (((hC j).comp continuous_fst).prodMk continuous_const)).clm_apply continuous_const

theorem generator_support (hs : HasCompactSupport F) :
    HasCompactSupport (Function.uncurry (generator r F)) := by
  apply HasCompactSupport.of_support_subset_isCompact hs
  intro x hx
  by_contra he
  have H := notMem_tsupport_iff_eventuallyEq.mp he
  have E : (fun w => F (w,x.2)) =ᶠ[𝓝 x.1] fun _ => 0 :=
    (show Continuous (fun w : AffineSpace n => (w,x.2)) by fun_prop).continuousAt.eventually H
  apply hx
  simp only [Function.uncurry,generator,affineGenerator,E.fderiv.fderiv_eq,H.fderiv.fderiv_eq]
  simp [dz,db,firstZ,firstB]

end FlagAreas.Joint
