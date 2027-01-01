module

public import FlagAreas.LogProcess

/-! Lift the matrix martingale problem to Dynkin identities on the logarithm cover. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Patching
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Geometry

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n}
    {r : Fin n} {D : Directions n} {B : Cov n} {f : Test n}

theorem matrix_squares (h : ∀ X : Frame n, matrixData D (X r) = rowModel B (X r))
    (hf : SmoothTest f) (X : Frame n) (hx : InChart X r) (a : Coord n) :
    squares D X r a f = angularGenerator B f (weights X r) a := by
  rw [squares_eq _ _ _ _ hx f (hf _ (weight_pos X r hx)), h]
  exact polar_apply B (X r) (weight_pos X r hx) f a

theorem MatrixProblem.chart (problem : MatrixProblem D P ℱ U)
    (h : ∀ X : Frame n, matrixData D (X r) = rowModel B (X r))
    (p : ContinuousFrame P ℱ U) (a : Coord n)
    (he : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → rowExp (logState a (rowPath U r) t ω) = U t ω r)
    (hf : SmoothTest f) (L : Row n) :
    ChartTest P ℱ (logState a (rowPath U r))
      (fun t ω => f (weights (U t ω) r) (wind (rowPath U r) t ω))
      (fun t ω => angularGenerator B f (weights (U t ω) r) (wind (rowPath U r) t ω)) L := by
  obtain ⟨F, hF, hlocal⟩ := local_extension a L hf
  let G (M : Mat n) := F (M r)
  have hG : ContDiff ℝ 2 G := hF.comp (row_smooth r)
  obtain ⟨δ, hd, hh⟩ := Metric.eventually_nhds_iff.mp hlocal.eventually_nhds
  refine ⟨δ, _, _, hd, problem G hG, p.bounded D hG, ?_, ?_⟩
  · have hc : Continuous (fun X : Frame n => G X) := hG.continuous.comp continuous_subtypeVal
    exact p.paths.mono fun ω hω => hc.comp_continuousOn hω
  · filter_upwards [he] with ω hω
    intro t ht hdist
    have hu : InChart (U t ω) r := by
      intro j
      rw [← hω t ht]
      exact exp_ne_zero _
    have hl := hh hdist
    have h₁ := hl.self_of_nhds
    have h₂ := local_operator hl D (U t ω) r (hω t ht)
    rw [hω t ht, logState_angles] at h₁
    rw [logState_angles, matrix_squares h hf _ hu] at h₂
    exact ⟨h₁.symm, h₂.symm⟩

theorem MatrixProblem.dynkin [IsProbabilityMeasure P] (problem : MatrixProblem D P ℱ U)
    (h : ∀ X : Frame n, matrixData D (X r) = rowModel B (X r))
    (hn : 2 ≤ n) (hv : InChart V r) (p : ContinuousFrame P ℱ U) (init : ∀ᵐ ω ∂P, U 0 ω = V)
    (hf : SmoothTest f) (b : BoundedTest P
      (fun t ω => f (weights (U t ω) r) (wind (rowPath U r) t ω))
      (fun t ω => angularGenerator B f (weights (U t ω) r) (wind (rowPath U r) t ω)))
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => ∫ ω, f (weights (U s ω) r) (wind (rowPath U r) s ω) ∂P)
      (∫ ω, angularGenerator B f (weights (U t ω) r) (wind (rowPath U r) t ω) ∂P)
      (Ici 0) t := by
  have H := problem.log_paths h hn hv p init
  exact chart_dynkin b (p.observed r (initialAngles V r)) univ
    (fun L _ => problem.chart h p _ (H.mono fun _ hω => hω.2) hf L)
    (H.mono fun _ hω => ⟨hω.1, fun _ _ => trivial⟩) t ht

end FlagAreas.Geometry
