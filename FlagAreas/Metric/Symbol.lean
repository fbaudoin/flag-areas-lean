module

public import FlagAreas.Metric.Column

/-! The inverse Berger metric as the covariance of the column fields. -/

open Filter Topology MeasureTheory Set Matrix Complex
open FlagAreas.Geometry hiding normalized
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Metric

open FlagAreas.Normal Berger Surface
variable {n : ℕ} {b : ℝ} {f g : Row n → ℂ}

open Wirtinger

abbrev Form (n : ℕ) := Row n →L[ℝ] ℂ

def outer (L K : Form n) : Hess (Fin n) :=
  LinearMap.toContinuousLinearMap
    (show Row n →ₗ[ℝ] Form n from
      { toFun := fun v => L v • K
        map_add' := by intros;ext1;simp [add_mul]
        map_smul' := by intros;ext1;simp [mul_assoc] })

def symm (L K : Form n) := outer L K + outer K L

theorem symm_eval (L K : Form n) (v w : Row n) :
    symm L K v w = L v * K w + K v * L w := rfl

def symbol (b : ℝ) (z : Row n) (L K : Form n) :=
  (∑ i, (L (Pi.single i 1) * K (Pi.single i 1) + L (Pi.single i I) * K (Pi.single i I))) -
    L z * K z + ((b:ℂ)^2 - 1) * (L (I • z) * K (I • z))

def tangent (U : Frame n) (r : Fin n) (H : Mat n) : Row n :=
  fun j => entry (column r U) j (move (flipFrame U) H)

theorem symbol_sum (b : ℝ) (U : Frame n) (r : Fin n) (L K : Form n) :
    (∑ i, ∑ j, L (tangent U r (basis b i j)) * K (tangent U r (basis b i j))) =
      symbol b (column r U) L K := by
  have H := berger_data b r (flipFrame U)
  have he := hessian_sum b (column r U) (fun i j => tangent U r (basis b i j))
    (fun i j => congrArg (fun c : RowData n => c.zz i j) H)
    (fun i j => congrArg (fun c : RowData n => c.zb i j) H)
    (symm L K) (by intro v w;rw [symm_eval,symm_eval];ring)
  have hd (v : Row n) : symm L K v v = 2 * (L v * K v) := by rw [symm_eval];ring
  simp only [euclideanTrace,hd,← mul_add,← Finset.mul_sum] at he
  unfold symbol
  linear_combination he / 2


def lift (r : Fin n) (f : Row n → ℂ) (M : Mat n) := f (Mᵀ r)

theorem lift_smooth (r : Fin n) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (lift r f) := hf.comp ((row_smooth r).comp flip_smooth)

theorem along_lift (U : Frame n) (r : Fin n) (A : Mat n) (hf : ContDiff ℝ 2 f) :
    along A (lift r f) U = fderiv ℝ f (column r U) (tangent U r A) := by
  let V := flipFrame U
  let D := move V A
  have hj : Jet (fun s => flow V D s r) (V r) (tangent U r A)
      (fun j => entry (V r) j (D^2)) := Jet.assemble (fun j => entry_flow V D r j)
  have he := ((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 hj.velocity).deriv
  rw [hj.value] at he
  have H := deriv_flow_test U A 0 ((lift_smooth r hf).differentiable (by norm_num))
  rw [flow_zero] at H
  refine H.symm.trans ?_
  simp only [D,V,move_flow,Berger.flip_flip] at he
  exact he

theorem lap_lift (U : Frame n) (r : Fin n) (b : ℝ) (hf : ContDiff ℝ 2 f) :
    lap (basis b) (lift r f) U = 2 * generator b f (column r U) := by
  rw [lap]
  congr 1
  exact (move_operator (basis b) (fun M => f (M r)) U).symm.trans
    (row_generator b (flipFrame U) r _ (berger_data b r (flipFrame U)) hf.contDiffAt)

def energy (b : ℝ) (f g : Row n → ℂ) (z : Row n) :=
  symbol b z (fderiv ℝ f z) (fderiv ℝ g z)

theorem pairing_lift (U : Frame n) (r : Fin n) (b : ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    pairing (basis b) (lift r f) (lift r g) U = energy b f g (column r U) := by
  simp only [pairing,along_lift U r _ hf,along_lift U r _ hg]
  exact symbol_sum b U r _ _


theorem energy_cont (b : ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    Continuous (energy b f g) := by
  have H := hf.continuous_fderiv (by norm_num)
  have G := hg.continuous_fderiv (by norm_num)
  unfold energy symbol
  fun_prop

theorem green (hn : 0 < n) (b : ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    (∫ z, f z * (2 * generator b g z) ∂normalized n) =
      -(∫ z, energy b f g z ∂normalized n) := by
  let r : Fin n := ⟨0,hn⟩
  have hc : Continuous (fun z => f z * (2 * generator b g z)) :=
    hf.continuous.mul (continuous_const.mul (generator_cont b hg))
  rw [← column_law r,integral_map (column_cont r).measurable.aemeasurable
    hc.measurable.aestronglyMeasurable,integral_map (column_cont r).measurable.aemeasurable
    (energy_cont b hf hg).measurable.aestronglyMeasurable]
  have H := Normal.green (basis b) (basis_skew b) (lift_smooth r hf) (lift_smooth r hg)
  simp only [lap_lift _ r b hg,pairing_lift _ r b hf hg] at H
  exact H

end FlagAreas.Metric
