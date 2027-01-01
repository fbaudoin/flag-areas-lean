module

public import FlagAreas.Area.Comparison
public import FlagAreas.Area.Unitary

/-! Existence of stochastic areas for solutions of the matrix problem.
Uniform affine sums are Cauchy in probability at each fixed time. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Area

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {D : Directions n}

theorem chart_stable [IsProbabilityMeasure P] (p : ContinuousFrame P ℱ U)
    (problem : MatrixProblem D P ℱ U) (hc : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → InChart (U t ω) r)
    (a : ℝ) (j : Fin n) {T : ℝ} (ht : 0 ≤ T) :
    Stable P (endpointSum a r j (affine U r) T) := by
  let M := Mesh.uniform T
  let E (k : ℕ) := error a r j (scale k) (scale_pos k)
  refine Stable.of_agree (D := fun k => meshSum (view (E k)) U M)
    (A := fun ω => wind (rowPath U r) T ω j)
    (partitionSum_measurable a r j (affine_entries p r) M) ?_ ?_ ?_
  · exact fun k => meshSum_measurable p M ht (error_smooth a r j (scale_pos k)).continuous
  · exact fun k => matrix_stable (error_smooth a r j (scale_pos k))
      (error_self a r j (scale_pos k)) p problem ht
  · filter_upwards [p.paths,hc] with ω hp hω
    exact mesh_agree a r j ω M ht hp hω

theorem area_exists [IsProbabilityMeasure P] (p : ContinuousFrame P ℱ U)
    (problem : MatrixProblem D P ℱ U) (hc : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → InChart (U t ω) r)
    (a : ℝ) :
    ∃ A : ℝ → Ω → State n, (∀ t, Measurable (A t)) ∧ IsEndpointArea a P r (affine U r) A := by
  have H (t : ℝ) (j : Fin n) : ∃ f : Ω → ℝ, Measurable f ∧
      (0 ≤ t → TendstoInMeasure P (endpointSum a r j (affine U r) t) atTop f) := by
    by_cases ht : 0 ≤ t
    · have hm := partitionSum_measurable a r j (affine_entries p r) (Mesh.uniform t)
      obtain ⟨f,hf⟩ := (chart_stable p problem hc a j ht).exists_limit hm
      have ha := hf.aemeasurable (fun i => (hm i).aemeasurable)
      exact ⟨ha.mk f, ha.measurable_mk, fun _ => hf.congr_right ha.ae_eq_mk⟩
    · exact ⟨fun _ => 0, measurable_const, fun h => (ht h).elim⟩
  choose f hm hf using H
  refine ⟨fun t ω => WithLp.toLp 2 (fun j => f t j ω), ?_, fun t ht j => hf t j ht⟩
  exact fun t => (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable.comp
    (Measurable.of_eval (hm t))

/-- The area and its weak limit are both obtained from a full unitary
martingale problem with an interior deterministic start. -/
theorem unitary_area_exists_limit (hn : 2 ≤ n) (hv : InChart V r)
    (P : ProbabilityMeasure Ω) (p : ContinuousFrame P ℱ U)
    (init : ∀ᵐ ω ∂(P : Measure Ω), U 0 ω = V) (problem : MatrixProblem direction P ℱ U) :
    ∃ A : ℝ → Ω → State n, (∀ t, Measurable (A t)) ∧
      IsArea P r (flagCoordinates (fun t ω => flag (U t ω)) r) A ∧
      Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) := by
  have hc := problem.nonexit (fun X => unitary_data X r) hn hv p.paths init
  obtain ⟨A,hm,ha⟩ := area_exists p problem hc 0
  have H : IsArea P r (flagCoordinates (fun t ω => flag (U t ω)) r) A := by
    rw [flagCoordinates_eq]
    exact ha
  exact ⟨A,hm,H,unitary_flag_area_limit hn hv P p init problem H⟩

end FlagAreas.Area
