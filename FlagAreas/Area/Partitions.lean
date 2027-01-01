module

public import FlagAreas.Area.Symmetry

/-! The area of the projected flag is independent of the deterministic
partitions and the relative weights of endpoint evaluations. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Area

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {D : Directions n}

theorem chart_close [IsProbabilityMeasure P] (p : ContinuousFrame P ℱ U)
    (problem : MatrixProblem D P ℱ U) (hc : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → InChart (U t ω) r)
    (a : ℝ) (j : Fin n) {T : ℝ} (ht : 0 ≤ T) (M L : Mesh T) :
    Close P (partitionSum a r j (affine U r) M) (partitionSum a r j (affine U r) L) := by
  let E (k : ℕ) := error a r j (scale k) (scale_pos k)
  refine Close.of_agree (D := fun k => meshSum (view (E k)) U M)
    (E := fun k => meshSum (view (E k)) U L)
    (A := fun ω => wind (rowPath U r) T ω j)
    (partitionSum_measurable a r j (affine_entries p r) M)
    (partitionSum_measurable a r j (affine_entries p r) L)
    (fun k => meshSum_measurable p M ht (error_smooth a r j (scale_pos k)).continuous)
    (fun k => meshSum_measurable p L ht (error_smooth a r j (scale_pos k)).continuous)
    (fun k => matrix_close (error_smooth a r j (scale_pos k))
      (error_self a r j (scale_pos k)) p problem ht M L) ?_ ?_
  · filter_upwards [p.paths,hc] with ω hp hω
    exact mesh_agree a r j ω M ht hp hω
  · filter_upwards [p.paths,hc] with ω hp hω
    exact mesh_agree a r j ω L ht hp hω

def AllSums (P : Measure Ω) (r : Fin n) (Z : ℝ → Ω → Mat n) (A : ℝ → Ω → State n) : Prop :=
  ∀ (T : ℝ), 0 ≤ T → ∀ (M : Mesh T) (a : ℝ) (j : Fin n),
    TendstoInMeasure P (partitionSum a r j Z M) atTop (fun ω => A T ω j)

theorem AllSums.left {Z : ℝ → Ω → Mat n} {A : ℝ → Ω → State n} (h : AllSums P r Z A) :
    IsArea P r Z A := fun T ht => h T ht (Mesh.uniform T) 0

theorem unitary_all_sums [IsProbabilityMeasure P] (p : ContinuousFrame P ℱ U)
    (problem : MatrixProblem direction P ℱ U) (hc : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → InChart (U t ω) r)
    {A : ℝ → Ω → State n} (area : IsArea P r (affine U r) A) :
    AllSums P r (affine U r) A := by
  intro T ht M a j
  have H := (unitary_endpoint_iff a r p problem hc).mpr area
  exact tendstoInMeasure_iff_measureReal_norm.mpr
    ((chart_close p problem hc a j ht M (Mesh.uniform T)).trans
      (Z := fun _ ω => A T ω j) (tendstoInMeasure_iff_measureReal_norm.mp (H T ht j)))

theorem unitary_partition_limit (hn : 2 ≤ n) (hv : InChart V r)
    (P : ProbabilityMeasure Ω) (p : ContinuousFrame P ℱ U)
    (init : ∀ᵐ ω ∂(P : Measure Ω), U 0 ω = V) (problem : MatrixProblem direction P ℱ U) :
    ∃ A : ℝ → Ω → State n, (∀ t, Measurable (A t)) ∧
      AllSums P r (flagCoordinates (fun t ω => flag (U t ω)) r) A ∧
      Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) := by
  obtain ⟨A,hm,ha,hl⟩ := unitary_area_exists_limit hn hv P p init problem
  refine ⟨A,hm,?_,hl⟩
  rw [flagCoordinates_eq] at ha ⊢
  exact unitary_all_sums p problem (problem.nonexit (fun X => unitary_data X r) hn hv p.paths init) ha

theorem horizontal_partition_limit (hn : 2 ≤ n) (hv : InChart V r)
    (P : ProbabilityMeasure Ω) (p : ContinuousFrame P ℱ U)
    (init : ∀ᵐ ω ∂(P : Measure Ω), U 0 ω = V) (problem : MatrixProblem horizontalDir P ℱ U) :
    AllSums P r (flagCoordinates (fun t ω => flag (U t ω)) r) (wind (rowPath U r)) ∧
    Tendsto (fun t => P.map (fun ω => t⁻¹ • wind (rowPath U r) t ω)) atTop (𝓝 (limitLaw n)) := by
  rw [flagCoordinates_eq]
  exact ⟨fun T ht M a => horizontal_partition_area a hn hv p init problem T ht M,
    horizontal_matrix_limit hn hv P p init problem⟩

end FlagAreas.Area
