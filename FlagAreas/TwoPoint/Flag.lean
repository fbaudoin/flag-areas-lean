module

public import FlagAreas.TwoPoint.Transfer
public import FlagAreas.Immersion.System

/-! The two-endpoint formula on any global diffusion started in the chart. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Endpoint FlagAreas.Dirichlet
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.TwoPoint

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}
    {u x y : Coord n} {t : ℝ}
open scoped FlagAreas.Normal
open Mixture Area Construction

variable {μ : Measure (Frame n)} {E : Set (Pair n)} [IsProbabilityMeasure P]

theorem matrix_formula (hn : 2 ≤ n) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem horizontalDir P ℱ U) (hi : ∀ᵐ ω ∂P, InChart (U 0 ω) r) :
    Formula P (massPath (rowPath U r)) (wind (rowPath U r)) :=
  fun t ht u => conditional hn ht u ((masses_meas p r le_rfl).prodMk (masses_meas p r ht.le))
    (wind_meas p r t) (fun _ he => matrix_test hn p hp hi ht u he)

theorem flag_formula (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r)
    (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ ω ∂P, ContinuousOn (fun t => A t ω) (Ici 0))
    (ha : ∀ t : ℝ≥0, Measurable (A t)) : Formula P (flagWeights X r) A := by
  obtain ⟨a,h⟩ := Immersion.reconstruct hn p hi
  have H := h.identify p (p.random_affine hi) s c
  have hm (v : ℝ) (hv : 0 ≤ v) : Measurable (flagWeights X r v) :=
    (Normal.pivot_cont r).measurable.comp (p.observed hv)
  intro t ht u
  refine conditional hn ht u ((hm 0 le_rfl).prodMk (hm t ht.le)) (ha ⟨t,ht.le⟩) ?_
  intro E he
  refine (integral_congr_ae ?_).trans (matrix_test hn h.cont h.problem
    (h.initial.mono fun _ hx => hx.1) ht u he)
  filter_upwards [H,h.projection] with ω hw hx
  have heq (v : ℝ) (hv : 0 ≤ v) :
      flagWeights X r v ω = massPath (rowPath (Immersion.recovered a r X) r) v ω := by
    rw [flagWeights,← (hx v hv).2.1,projection,flag_weights]
    rfl
  simp only [observation,ends,data,heq 0 le_rfl,heq t ht.le,hw t ht.le]

end FlagAreas.TwoPoint
