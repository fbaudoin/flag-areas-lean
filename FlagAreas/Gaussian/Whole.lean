module

public import FlagAreas.Gaussian.Infinite
public import FlagAreas.Immersion.Gaussian
public import FlagAreas.Winding.Independent

/-! Conditioning the flag and sphere windings on the full radial path. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching FlagAreas.Geometry FlagAreas.Endpoint
open scoped NNReal FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}
    {f g : Ω → ℂ} {T : ℝ≥0}
    {B : Cov n} {τ : ℕ → ℝ≥0} {d : ℕ}

open ProbabilityTheory

variable [IsProbabilityMeasure P]


open Area

theorem flag_whole (hn : 2 ≤ n) {X : ℝ → Ω → FullFlag n} {r : Fin n}
    (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r)
    (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ x ∂P, ContinuousOn (fun t => A t x) (Ici 0))
    (hm : ∀ t : ℝ≥0, Measurable (A t)) :
    WholeIncrements 0 P (flagWeights X r) A := by
  have hz : Observed ℱ (flagWeights X r) := by
    intro t ht
    rw [Real.toNNReal_of_nonneg ht]
    exact (Normal.pivot_cont r).measurable.comp (p.adapted ⟨t,ht⟩)
  intro τ d hτ
  exact ConditionalIncrements.whole (Immersion.gaussian_area hn p hi s c hm).2.2 hz hm
    (fun _ _ => rfl) hτ

theorem sphere_whole {b : ℝ} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    (p : Berger.Model b P ℱ U) (hn : 2 ≤ n) (hv : InChart V r)
    (init : ∀ᵐ ω ∂P, U 0 ω = V) :
    WholeIncrements (berger b) P (massPath (rowPath U r)) (wind (rowPath U r)) :=
  MeshFormula.whole (p.charts hn hv init).increments (masses_obs p.cont r)
    (fun T => (p.interior hn hv init).angle T) (by intro i j; simp [berger,eq_comm])

end FlagAreas.Gaussian
