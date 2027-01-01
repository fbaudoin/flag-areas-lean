module

public import FlagAreas.Winding.Sphere
public import FlagAreas.Gaussian.JointLaw

/-! Conditional independence of Berger winding increments, including zero speed. -/

open Filter Topology MeasureTheory Set FlagAreas.Endpoint FlagAreas.Dirichlet
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Winding

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Coord n} {Z : Ω → State n} {x y : Coord n} {t b ε : ℝ}
    {ℱ : Filtration ℝ≥0 m} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n} {T : ℝ≥0}
    {F : State n → Coord n → ℂ}

open Geometry Gaussian

variable [IsProbabilityMeasure P]

variable {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}

theorem increments (p : Berger.Model b P ℱ U) (hn : 2 ≤ n) (hv : InChart V r)
    (init : ∀ᵐ ω ∂P, U 0 ω = V) :
    Gaussian.ConditionalIncrements (berger b) P (massPath (rowPath U r)) (wind (rowPath U r)) := by
  exact Gaussian.MeshFormula.conditional (p.charts hn hv init).increments (masses_obs p.cont r)
    (fun T => (p.interior hn hv init).angle T) (by
      intro i j
      simp [berger,eq_comm])

end FlagAreas.Winding
