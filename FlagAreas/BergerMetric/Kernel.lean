module

public import FlagAreas.BergerMetric.Normalized
public import FlagAreas.BergerMetric.Unique
public import FlagAreas.GlobalHeat.Events

/-! The global heat density relative to the intrinsic probability volume. -/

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

open scoped NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Sphere n}

open scoped ENNReal
variable {s t : ℝ}


def heat (b t : ℝ) (x y : Sphere n) := GlobalHeat.kernel b t (position x) (position y)

def density (b t : ℝ) (x y : Sphere n) := ENNReal.ofReal (heat b t x y)

omit [NeZero n] in
theorem positive (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (x y : Sphere n) :
    0 < heat b t x y := GlobalHeat.positive hn hb ht (sphere x) (sphere y)

omit [NeZero n] in
theorem symmetric (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (x y : Sphere n) :
    heat b t y x = heat b t x y := GlobalHeat.symmetric hn hb ht (sphere x) (sphere y)

omit [NeZero n] in
theorem continuous (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) :
    Continuous (Function.uncurry (heat (n := n) b t)) :=
  (GlobalHeat.continuous hn hb ht).comp_continuous
    (((position_cont n).comp continuous_fst).prodMk ((position_cont n).comp continuous_snd))
    (fun p => ⟨sphere p.1,sphere p.2⟩)

theorem mass (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (x : Sphere n) :
    ∫⁻ y, density b t x y ∂probability n hb = 1 := by
  have H := GlobalHeat.mass hn hb ht (sphere x)
  have hm : Measurable (GlobalHeat.density b t (row x.val)) :=
    (GlobalHeat.density_meas hn hb ht).of_uncurry_left
  rw [← normalized n hb,lintegral_map hm Surface.row_meas] at H
  exact H

theorem convolution (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hs : 0 < s) (x y : Sphere n) :
    (∫⁻ z, density b t x z * density b s z y ∂probability n hb) = density b (t+s) x y := by
  have H := GlobalHeat.convolution hn hb ht hs (sphere x) (sphere y)
  have hm : Measurable (GlobalHeat.density b t (row x.val)) :=
    (GlobalHeat.density_meas hn hb ht).of_uncurry_left
  have hk : Measurable (fun z => GlobalHeat.density b s z (row y.val)) :=
    (GlobalHeat.density_meas hn hb hs).of_uncurry_right
  rw [← normalized n hb,lintegral_map (show Measurable (fun z => GlobalHeat.density b t (row x.val) z * GlobalHeat.density b s z (row y.val)) from hm.mul hk) Surface.row_meas] at H
  exact H

end FlagAreas.BergerMetric
