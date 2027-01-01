module

public import FlagAreas.Area.Sums
public import FlagAreas.Area.Transfer
public import FlagAreas.Geometry.Flags

/-! Stochastic area as a limit in probability of affine sums, and its Cauchy law. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Patching
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas

namespace Geometry

variable {n : ℕ}

def FullFlag.chart (W : FullFlag n) (r : Fin n) : Mat n :=
  Quotient.lift (fun U => Geometry.chart U r)
    (fun _ _ h => SamePhases.chart_eq h r) ((quotientEquiv n).symm W)

@[simp] theorem flag_chart (U : Frame n) (r : Fin n) :
    (flag U).chart r = chart U r := by
  change ((quotientEquiv n) (Quotient.mk _ U)).chart r = _
  rw [FullFlag.chart, Equiv.symm_apply_apply]
  rfl

end Geometry

namespace Area

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}

/-- At every fixed time, use weight a on the right endpoint and 1-a on the left. -/
def IsEndpointArea (a : ℝ) (P : Measure Ω) (r : Fin n) (Z : ℝ → Ω → Mat n)
    (A : ℝ → Ω → State n) : Prop :=
  ∀ T, 0 ≤ T → ∀ j, TendstoInMeasure P (endpointSum a r j Z T) atTop (fun ω => A T ω j)

/-- Coordinatewise Itô sums at every fixed time on the uniform partitions. -/
def IsArea (P : Measure Ω) (r : Fin n) (Z : ℝ → Ω → Mat n) (A : ℝ → Ω → State n) : Prop :=
  ∀ T, 0 ≤ T → ∀ j, TendstoInMeasure P (chartSum r j Z T) atTop (fun ω => A T ω j)

theorem IsArea.unique {Z : ℝ → Ω → Mat n} {A B : ℝ → Ω → State n}
    (h : IsArea P r Z A) (h' : IsArea P r Z B) {t : ℝ} (ht : 0 ≤ t) :
    A t =ᵐ[P] B t := by
  have he := ae_all_iff.mpr (fun j => tendstoInMeasure_ae_unique (h t ht j) (h' t ht j))
  filter_upwards [he] with ω hω
  ext j
  exact hω j

theorem meshSum_measurable (p : ContinuousFrame P ℱ U) {T : ℝ} (M : Mesh T) (ht : 0 ≤ T)
    {f : Mat n × Mat n → ℝ} (hf : Continuous f) (N : ℕ) :
    Measurable (meshSum (view f) U M N) := by
  have h (k : ℕ) : StronglyMeasurable (U (M.time N k)) :=
    (frame_observed p _ (M.nonneg ht N k)).mono (ℱ.le _)
  have hc : Continuous (Function.uncurry (view f)) :=
    hf.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))
  exact Finset.measurable_fun_sum _ fun k _ =>
    (hc.comp_stronglyMeasurable ((h k).prodMk (h (k+1)))).measurable

theorem horizontal_partition_area (a : ℝ) [IsProbabilityMeasure P] (hn : 2 ≤ n) (hv : InChart V r)
    (p : ContinuousFrame P ℱ U) (init : ∀ᵐ ω ∂P, U 0 ω = V)
    (problem : MatrixProblem horizontalDir P ℱ U) :
    ∀ T, 0 ≤ T → ∀ (M : Mesh T) j,
      TendstoInMeasure P (partitionSum a r j (affine U r) M) atTop
        (fun ω => wind (rowPath U r) T ω j) := by
  have H := problem.nonexit (fun X => horizontal_data X r) hn hv p.paths init
  have hm (t : ℝ) (i j : Fin n) : Measurable fun ω => U t ω i j := by
    rcases lt_or_ge t 0 with ht | ht
    · exact p.negative t ht i j
    · exact (p.entry ⟨t, ht⟩ i j).mono (ℱ.le _) le_rfl
  intro T ht M j
  refine tendsto_of_agree ?_ (fun k => error_vanish a p problem r j (scale_pos k) M ht) ?_
  · intro k N
    have hw := wind_measurable (Z := rowPath U r) T (fun s _ i => hm s r i)
    have hw' := (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).measurable.comp hw
    exact measurableSet_eq_fun
      (meshSum_measurable p M ht (error_smooth a r j (scale_pos k)).continuous N)
      (hw'.sub (partitionSum_measurable a r j (fun s i l => (hm s i l).div (hm s r l)) M N))
  · filter_upwards [p.paths,H] with ω hp hω
    exact mesh_agree a r j ω M ht hp hω

theorem horizontal_endpoint_area (a : ℝ) [IsProbabilityMeasure P] (hn : 2 ≤ n) (hv : InChart V r)
    (p : ContinuousFrame P ℱ U) (init : ∀ᵐ ω ∂P, U 0 ω = V)
    (problem : MatrixProblem horizontalDir P ℱ U) :
    IsEndpointArea a P r (affine U r) (wind (rowPath U r)) :=
  fun T ht => horizontal_partition_area a hn hv p init problem T ht (Mesh.uniform T)

theorem horizontal_area [IsProbabilityMeasure P] (hn : 2 ≤ n) (hv : InChart V r)
    (p : ContinuousFrame P ℱ U) (init : ∀ᵐ ω ∂P, U 0 ω = V)
    (problem : MatrixProblem horizontalDir P ℱ U) :
    IsArea P r (affine U r) (wind (rowPath U r)) :=
  horizontal_endpoint_area 0 hn hv p init problem

/-- Left and symmetric sums have the same limits in probability at each fixed time. -/
theorem ito_iff_symmetric [IsProbabilityMeasure P] (hn : 2 ≤ n) (hv : InChart V r)
    (p : ContinuousFrame P ℱ U) (init : ∀ᵐ ω ∂P, U 0 ω = V)
    (problem : MatrixProblem horizontalDir P ℱ U) (A : ℝ → Ω → State n) :
    IsArea P r (affine U r) A ↔ IsEndpointArea (1/2) P r (affine U r) A := by
  have H := horizontal_area hn hv p init problem
  have K := horizontal_endpoint_area (1/2) hn hv p init problem
  constructor
  · intro h T ht j
    exact (K T ht j).congr_right (tendstoInMeasure_ae_unique (H T ht j) (h T ht j))
  · intro h T ht j
    exact (H T ht j).congr_right (tendstoInMeasure_ae_unique (K T ht j) (h T ht j))

def flagCoordinates (W : ℝ → Ω → FullFlag n) (r : Fin n) (t : ℝ) (ω : Ω) : Mat n :=
  (W t ω).chart r

omit m in
@[simp] theorem flagCoordinates_eq (U : ℝ → Ω → Frame n) (r : Fin n) :
    flagCoordinates (fun t ω => flag (U t ω)) r = affine U r := by
  funext t ω
  exact flag_chart _ _

theorem flag_area_limit (hn : 2 ≤ n) (hv : InChart V r)
    (P : ProbabilityMeasure Ω) (p : ContinuousFrame P ℱ U)
    (init : ∀ᵐ ω ∂(P : Measure Ω), U 0 ω = V) (problem : MatrixProblem horizontalDir P ℱ U)
    {A : ℝ → Ω → State n}
    (area : IsArea P r (flagCoordinates (fun t ω => flag (U t ω)) r) A) :
    Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) := by
  have ha : IsArea P r (affine U r) A := by
    simpa using area
  have hw := horizontal_area hn hv p init problem
  refine (horizontal_matrix_limit hn hv P p init problem).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  apply Subtype.ext
  exact Measure.map_congr ((hw.unique ha ht).mono fun ω h => congrArg (t⁻¹ • ·) h)

end Area
end FlagAreas
