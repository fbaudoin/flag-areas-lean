module

public import FlagAreas.BergerMetric.Gradient
public import FlagAreas.BergerMetric.Normalized
public import Mathlib.Topology.TietzeExtension

/-! The weak Laplace–Beltrami identity with intrinsic gradients and probability volume. -/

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

variable {f : Sphere n → ℝ} {F : Row n → ℝ}

attribute [local instance] tanNormable
open MeasureTheory
variable {g : Sphere n → ℝ} {G L : Row n → ℝ}


def Weak (hb : b ≠ 0) (k : ContMDiff I 𝓘(ℝ, ℝ) 2 g) (l : Sphere n → ℝ) : Prop :=
  letI := bundle n hb
  Continuous l ∧ ∀ (f : Sphere n → ℝ) (h : ContMDiff I 𝓘(ℝ, ℝ) 2 f),
    (∫ x, f x * l x ∂probability n hb) =
      -(∫ x, inner ℝ (grad b k x) (grad b h x) ∂probability n hb)

omit [NeZero n] in
theorem position_cont (n : ℕ) : Continuous (position (n := n)) :=
  Surface.row_cont.comp continuous_subtypeVal

omit [NeZero n] in
theorem energy_cont (b : ℝ) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) :
    Continuous (fun z => Metric.metric b z (Metric.gradient b G z) (Metric.gradient b F z)) := by
  have H := hG.continuous_fderiv (by norm_num)
  have K := hF.continuous_fderiv (by norm_num)
  unfold Metric.metric Metric.gradient Metric.sharp Metric.flat Metric.dot
  have he (x y : ℝ) : Complex.mk x y = (x : ℂ) + y * Complex.I := by apply Complex.ext <;> simp
  simp only [he]
  fun_prop

theorem integral_energy (hb : b ≠ 0) (h : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (k : ContMDiff I 𝓘(ℝ, ℝ) 2 g)
    (hF : ContDiff ℝ 2 F) (eF : ∀ x, F (position x) = f x)
    (hG : ContDiff ℝ 2 G) (eG : ∀ x, G (position x) = g x) :
    letI := bundle n hb
    (∫ x, inner ℝ (grad b k x) (grad b h x) ∂probability n hb) =
      ∫ z, Metric.metric b z (Metric.gradient b G z) (Metric.gradient b F z) ∂Surface.normalized n := by
  let := bundle n hb
  rw [← normalized n hb,integral_map Surface.row_meas.aemeasurable
    (energy_cont b hF hG).aestronglyMeasurable]
  simp_rw [inner_eq hb,gradient_velocity hb k hG eG,gradient_velocity hb h hF eF]
  rfl


theorem weak_iff (hb : b ≠ 0) (k : ContMDiff I 𝓘(ℝ, ℝ) 2 g)
    (hG : ContDiff ℝ 2 G) (eG : ∀ x, G (position x) = g x) (hL : Continuous L) :
    Weak hb k (L ∘ position) ↔ Metric.Weak b G L := by
  let := bundle n hb
  have E {F : Row n → ℝ} (hF : ContDiff ℝ 2 F) :
      (∫ z, F z * L z ∂Surface.normalized n) =
        ∫ x, F (position x) * L (position x) ∂probability n hb := by
    rw [← normalized n hb,integral_map Surface.row_meas.aemeasurable
      (show Continuous (fun z => F z * L z) from hF.continuous.mul hL).aestronglyMeasurable]
    rfl
  constructor
  · intro p
    refine ⟨hL,fun F hF => ?_⟩
    rw [E hF,← integral_energy hb (restrict hF) k hF (fun _ => rfl) hG eG]
    exact p.2 _ (restrict hF)
  · intro p
    refine ⟨hL.comp (position_cont n),fun f h => ?_⟩
    obtain ⟨F,hF,eF⟩ := extension h
    have H := p.2 F hF
    rw [E hF,← integral_energy hb h k hF eF hG eG] at H
    simpa only [position,eF,Function.comp_apply] using H

end FlagAreas.BergerMetric
