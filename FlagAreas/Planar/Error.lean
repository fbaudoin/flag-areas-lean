module

public import FlagAreas.Berger.Brownian
public import FlagAreas.Area.Mesh
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The local winding error is odd under reflection in the radial axis. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Planar

open Area
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℝ → Ω → Row n} {z : Row n} {s t T : ℝ} {a x : ℂ} {R : ℝ}

def err (u : ℂ) : ℝ :=
  if ‖u‖ ≤ 1/2 then (1+u).arg - u.im else 0

theorem err_meas : Measurable err :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const)
    ((Complex.measurable_arg.comp (measurable_const.add measurable_id)).sub
      Complex.continuous_im.measurable) measurable_const

theorem err_bound (u : ℂ) : |err u| ≤ ‖u‖^2 := by
  unfold err
  split_ifs with h
  · have H := Complex.norm_log_one_add_sub_self_le (z := u) (by linarith)
    have h' := (Complex.abs_im_le_norm (Complex.log (1+u)-u)).trans H
    rw [Complex.sub_im,Complex.log_im] at h'
    refine h'.trans ?_
    have hi : (1-‖u‖)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-‖u‖)).mpr
      (by linarith)
    linarith [mul_le_mul_of_nonneg_left hi (sq_nonneg ‖u‖)]
  simp

theorem odd (u : ℂ) : err (conj u) = - err u := by
  unfold err
  rw [Complex.norm_conj]
  split_ifs with h
  · have hs : 1+u ∈ Complex.slitPlane := by
      left
      rw [Complex.add_re,Complex.one_re]
      linarith [(abs_le.mp (Complex.abs_re_le_norm u)).1]
    rw [← map_one (starRingEnd ℂ),← map_add,Complex.arg_conj,
      ite_eq_right (Complex.slitPlane_arg_ne_pi hs),Complex.conj_im,map_one]
    ring
  simp

end FlagAreas.Planar
