module

public import FlagAreas.Spherical.Start
public import FlagAreas.TwoPoint.Event

/-! Restart of the Berger martingale problem on a past event. -/

open Filter Topology MeasureTheory Set Matrix Complex
open FlagAreas.Geometry hiding normalized
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Spherical

open Berger Construction
open scoped FlagAreas.Normal
variable {n : ℕ} {b : ℝ} {z : Row n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {Z : ℝ → Ω → Row n}

open ProbabilityTheory Mixture
open scoped ENNReal
variable [IsProbabilityMeasure P] {s t : ℝ} {A : Set Ω}

def shift (a : ℝ≥0) (Z : ℝ → Ω → Row n) (t : ℝ) := Z (a+t)

theorem restart (p : Diffusion b P ℱ Z) (a : ℝ≥0) :
    Diffusion b P (Normal.later ℱ a) (shift a Z) := by
  constructor
  · intro s hs
    have H := p.observed ((a : ℝ)+s) (add_nonneg a.val_nonneg hs)
    erw [Real.toNNReal_add a.val_nonneg hs,Real.toNNReal_coe] at H
    exact H
  · filter_upwards [p.paths] with x hx
    exact ⟨hx.1.comp (f := fun t : ℝ => a+t) (by fun_prop) fun _ ht => add_nonneg a.val_nonneg ht,
      fun t ht => hx.2 _ (add_nonneg a.val_nonneg ht)⟩
  intro f hf
  have H := p.observed (a : ℝ) a.val_nonneg
  erw [Real.toNNReal_coe] at H
  exact Normal.restart a (p.tests f hf)
    (hf.continuous.measurable.comp H).stronglyMeasurable
    (sphere_int (p.toMoments.support a.val_nonneg univ) hf.continuous |>
      fun h => by
        rw [Measure.restrict_univ,integrable_map_measure hf.continuous.measurable.aestronglyMeasurable
          (p.meas a.val_nonneg).aemeasurable] at h
        exact h)
    (p.bounded hf).paths

theorem on_event (p : Diffusion b P ℱ Z) (a : ℝ≥0) (ha : MeasurableSet[ℱ a] A)
    (hA : P A ≠ 0) : Diffusion b (cond P A) (Normal.later ℱ a) (shift a Z) := by
  have q := restart p a
  have h : MeasurableSet[Normal.later ℱ a 0] A := by
    change MeasurableSet[ℱ (a+0)] A
    rwa [add_zero]
  refine ⟨q.observed,cond_absolutelyContinuous.ae_le q.paths,?_⟩
  intro f hf
  obtain ⟨τ,hτ,M,hM,e⟩ := q.tests f hf
  exact ⟨τ,cond_absolutelyContinuous.ae_le hτ,M,fun k =>
    TwoPoint.martingale_event (hM k) h hA,cond_absolutelyContinuous.ae_le e⟩

end FlagAreas.Spherical
