module

public import FlagAreas.Hopf.Fiber
public import FlagAreas.Metric.Problem

/-! The row projection sends unitary Brownian motion to the Berger diffusion. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal FlagAreas.Atlas Manifold
open scoped FlagAreas.Unitary

@[expose] public noncomputable section

namespace FlagAreas.Hopf

open Berger Wirtinger Bundle
open FlagAreas.Metric (dot Covector symbol complexify sharp)
open FlagAreas.Unitary (Tangent velocity axesU)
attribute [local instance] Unitary.tanNormable
attribute [local instance high] Riemann.matrixTopology
variable {n : ℕ} {U : Frame n} {r : Fin n} {z v w : Row n}



open MeasureTheory
open scoped NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Frame n}

theorem generator_eq (U : Frame n) (r : Fin n) {f : Row n → ℂ} (hf : ContDiff ℝ 2 f) :
    Unitary.traceLap (fun V => f (V r)) U / 2 = generator speed f (U r) := by
  exact (Unitary.traceLap_matrix (fun M => f (M r)) U).trans
    (row_generator speed U r direction (data U r) hf.contDiffAt)

theorem diffusion (r : Fin n) (p : ContinuousFrame P ℱ X) (h : Unitary.Problem P ℱ X) :
    Diffusion speed P ℱ (rowPath X r) := by
  constructor
  · intro s hs
    have H := p.entry s.toNNReal r
    rw [Real.coe_toNNReal _ hs] at H
    let _ := ℱ s.toNNReal
    exact Measurable.of_eval H
  · have hc : Continuous (fun V : Frame n => V r) :=
      (row_smooth r).continuous.comp continuous_subtypeVal
    exact p.paths.mono fun y hy =>
      ⟨hc.comp_continuousOn hy,fun s _ => on (X s y) r⟩
  · intro f hf
    have H := h (fun V => f (V r)) (Unitary.restrict (hf.comp (row_smooth r)))
    simp_rw [generator_eq _ _ hf] at H
    exact H

theorem brownian (r : Fin n) (p : ContinuousFrame P ℱ X) (h : Unitary.Problem P ℱ X) :
    Metric.Problem speed P ℱ (rowPath X r) :=
  Metric.problem (Nat.zero_le _ |>.trans_lt r.isLt) speed_ne (diffusion r p h)

end FlagAreas.Hopf
