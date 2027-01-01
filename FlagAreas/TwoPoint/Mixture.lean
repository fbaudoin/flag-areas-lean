module

public import FlagAreas.TwoPoint.Test
public import FlagAreas.Mixture.Horizontal

/-! Conditioning the horizontal model with an independent initial frame. -/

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

def data (r : Fin n) (U : ℝ → Ω → Frame n) (t : ℝ) :=
  observation (massPath (rowPath U r)) (wind (rowPath U r)) t

omit [IsProbabilityMeasure P] in
theorem masses_meas (p : ContinuousFrame P ℱ U) (r : Fin n) (ht : 0 ≤ t) :
    Measurable (massPath (rowPath U r) t) :=
  (Gaussian.masses_obs p r t ht).mono (ℱ.le _) le_rfl

omit [IsProbabilityMeasure P] in
theorem data_meas (p : ContinuousFrame P ℱ U) (r : Fin n) (ht : 0 ≤ t) :
    Measurable (data r U t) :=
  ((masses_meas p r le_rfl).prodMk (masses_meas p r ht)).prodMk (wind_meas p r t)

theorem deterministic (hn : 2 ≤ n) (hv : InChart V r)
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem horizontalDir P ℱ U)
    (hi : ∀ᵐ ω ∂P, U 0 ω = V) (ht : 0 < t) (u : Coord n) (he : MeasurableSet E) :
    ∫ ω, test u t E (data r U t ω) ∂P = 0 := by
  have H := horizontal_conditional hn hv P.toProbabilityMeasure p hi hp
    (horizontal_partition_limit hn hv P.toProbabilityMeasure p hi hp).1.left
  have eq : flagWeights (projection U) r = massPath (rowPath U r) := by
    funext s ω
    rw [flagWeights,projection,flag_weights]
    rfl
  rw [eq] at H
  have hy : ∀ᵐ ω ∂P, inside (massPath (rowPath U r) t ω) :=
    (hp.nonexit (fun W => horizontal_data W r) hn hv p.paths hi).mono fun _ hω =>
      ⟨weight_pos _ _ (hω t ht.le),weights_sum _ _⟩
  have hx : inside (weights V r) := ⟨weight_pos _ _ hv,weights_sum _ _⟩
  refine (integral_congr_ae ?_).trans (fixed_test hn hx H ht hy u
    (masses_meas p r ht.le) (wind_meas p r t) he)
  filter_upwards [hi] with ω hω
  have e : massPath (rowPath U r) 0 ω = weights V r := by
    change weights (U 0 ω) r = _
    rw [hω]
  simp only [data,observation,ends,e]

theorem mixture [IsProbabilityMeasure μ] (hn : 2 ≤ n) (hv : ∀ᵐ V ∂μ, InChart V r)
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem horizontalDir P ℱ U)
    (hi : ∀ᵐ ω ∂P, U 0 ω = 1) (ht : 0 < t) (u : Coord n) (he : MeasurableSet E) :
    ∫ z, test u t E (data r (motion U) t z) ∂μ.prod P = 0 := by
  rw [integral_prod _ (test_int hn u ht he (data_meas (motion_cont μ p) r ht.le))]
  apply integral_eq_zero_of_ae
  filter_upwards [hv] with V hV
  have h : ∀ᵐ ω ∂P, shifted V U 0 ω = V := hi.mono fun _ hx => by simp [Mixture.shifted,hx]
  exact deterministic hn hV (shifted_cont V p) (shifted_problem V hp) h ht u he

end FlagAreas.TwoPoint
