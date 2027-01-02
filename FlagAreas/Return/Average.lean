module

public import FlagAreas.GlobalHeat.Events

/-! Averages over shrinking neighborhoods on the sphere. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Return

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

open Bridge Spectral
open scoped FlagAreas.Normal
open Surface (vector polar phase)
variable {w y : Row n} {μ : Measure (Coord n)}


variable {A : Set (Pinned.Path n)} {E : Set (ℝ≥0 → Row n)} {D : Set (Row n)}
    [IsProbabilityMeasure R]
open Doob (Past history observed)


variable {ι : Type*} {l : Filter ι} {B : ι → Set (Row n)}

structure Shrinks (l : Filter ι) (B : ι → Set (Row n)) (z : Row n) : Prop where
  meas : ∀ i, MeasurableSet (B i)
  pos : ∀ᶠ i in l, 0 < normalized n (B i)
  small : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, B i ⊆ Metric.ball z δ

theorem average (hn : 0 < n) (h : Shrinks l B z)
    {f : Row n → ℝ≥0∞} (hm : Measurable f)
    (hc : ContinuousWithinAt f (GlobalHeat.sphereSet n) z) (hf : f z ≠ ∞)
    (hi : ∫⁻ x, f x ∂normalized n ≠ ∞) :
    Tendsto (fun i => (∫⁻ x in B i, f x ∂normalized n).toReal /
      (normalized n).real (B i)) l (𝓝 (f z).toReal) := by
  have := Doob.normalized_prob (n := n) hn
  have hC : ContinuousWithinAt (fun x => (f x).toReal) (GlobalHeat.sphereSet n) z :=
    (ENNReal.continuousAt_toReal hf).comp_continuousWithinAt hc
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hd,H⟩ := Metric.continuousWithinAt_iff.mp hC (ε/2) (half_pos hε)
  filter_upwards [h.pos,h.small δ hd] with i hp hs
  have hpos : 0 < (normalized n).real (B i) :=
    ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  let ν := (normalized n).restrict (B i)
  have he : ν.real univ = (normalized n).real (B i) := measureReal_restrict_apply_univ _
  have hb : ∀ᵐ x ∂ν, ‖(f x).toReal - (f z).toReal‖ ≤ ε/2 := by
    filter_upwards [ae_restrict_of_ae (GlobalHeat.sphere_ae hn),ae_restrict_mem (h.meas i)]
      with x hx hx'
    rw [← dist_eq_norm]
    exact (H hx (hs hx')).le
  have hi' := (integrable_toReal_of_lintegral_ne_top hm.aemeasurable hi).restrict (s := B i)
  have K := norm_integral_le_of_norm_le (integrable_const (μ := ν) (ε/2)) hb
  rw [integral_sub hi' (integrable_const _),integral_const,integral_const,he,smul_eq_mul,
    smul_eq_mul,Real.norm_eq_abs,integral_toReal hm.aemeasurable (ae_restrict_of_ae
      (ae_lt_top hm hi))] at K
  rw [Real.dist_eq,div_sub' hpos.ne',abs_div,abs_of_pos hpos,div_lt_iff₀ hpos]
  exact K.trans_lt (by nlinarith)

end FlagAreas.Return
