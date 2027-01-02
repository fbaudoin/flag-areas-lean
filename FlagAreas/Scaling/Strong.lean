module

public import FlagAreas.Scaling.Flag
public import FlagAreas.StrongAngle.Flag

/-! The finite-grid limit on the original strong solution space. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Endpoint FlagAreas.Gaussian
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Scaling

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t : ℝ} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}
    {B : Cov n} {S T : ℝ≥0} {f : Ω → ℂ} {u : Coord n} {b : ℝ}
    [IsProbabilityMeasure P]

open StrongAngle
open scoped FlagAreas.Normal

variable {C : Driver.Noise n Ω} {τ : ℕ → ℝ≥0}

theorem strong (hn : 2 ≤ n) (R : ProbabilityMeasure Ω)
    (p : Solution (R : Measure Ω) ℱ Y C (Driver.off n) A)
    (hi : ∀ᵐ x ∂(R : Measure Ω), Dirichlet.inside (Y 0 x))
    (hτ : Monotone τ) (d : ℕ) :
    Tendsto (fun t => R.map (scaled A τ d t)) atTop (𝓝 (target n τ d)) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨W,q,h,h₀⟩ := p.reference hi 0
  obtain ⟨D,U,B,Z,H,_,hd,hc,hs,_⟩ := Immersion.realize hn R q h
  have e := p.flag H (Measure.map_congr h₀)
  have L := flag hn q h hs.left (hc.mono fun _ hx => hx.continuousOn) hτ d
  refine L.congr' (.of_forall fun t => ?_)
  let F (z : (ℝ≥0 → Coord n) × (ℝ≥0 → State n)) : Frequencies n d :=
    WithLp.toLp 2 (fun i => t⁻¹ • (z.2 (clock (τ (i.val+1)) t) - z.2 (clock (τ i.val) t)))
  have mf : Measurable F := by
    refine (WithLp.measurable_toLp _ _).comp (Measurable.of_eval fun i => ?_)
    fun_prop
  have hz : Measurable (joint (flagWeights W 0) D) :=
    (Measurable.of_eval fun a => (Normal.pivot_cont 0).measurable.comp
      (q.observed a.coe_nonneg)).prodMk (Measurable.of_eval fun a => (hd a).mono (ℱ.le _) le_rfl)
  have K := congrArg (Measure.map F) e
  rw [Measure.map_map mf hz,Measure.map_map mf p.meas] at K
  exact Subtype.ext K

end FlagAreas.Scaling
