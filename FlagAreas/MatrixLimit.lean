module

public import FlagAreas.MatrixTransfer

/-! Simultaneous winding and horizontal area limits from a matrix martingale
problem alone. Angles are constructed from the input process. -/

open Filter Topology MeasureTheory Set Matrix Complex
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Geometry

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n}
    {r : Fin n} {D : Directions n} {B : Cov n}

/-- Real radial tests come from globally smooth observables. -/
theorem MatrixProblem.radial (problem : MatrixProblem D P ℱ U)
    (h : ∀ X : Frame n, matrixData D (X r) = rowModel B (X r))
    (j : Fin n) (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) :
    LocalTest P ℱ (fun t ω => g (weights (U t ω) r j))
      (fun t ω => radialGenerator (n - 1 : ℝ) g (weights (U t ω) r j)) := by
  let G (M : Mat n) := (g (masses (M r) j) : ℂ)
  have hc : ContDiff ℝ 2 G :=
    Complex.ofRealCLM.contDiff.comp (hg.comp
      ((show ContDiff ℝ 2 (fun y : Coord n => y j) by fun_prop).comp (masses_smooth.comp (row_smooth r))))
  have he (X : Frame n) :
      matrixOperator D G X = ↑(radialGenerator (n - 1 : ℝ) g (weights X r j)) := by
    let f (y : Coord n) := (g (y j) : ℂ)
    have hf : ContDiffAt ℝ 2 (fun p : Coord n × Coord n => f p.1) (weights X r, 0) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hg.contDiffAt.comp _
        (show ContDiffAt ℝ 2 (fun p : Coord n × Coord n => p.1 j) (weights X r, 0)
          by fun_prop))
    change squares D X r 0 (fun y _ => f y) = _
    rw [squares_radial D X r 0 f hf, h]
    exact (polar_radial B (X r) f 0).trans (jointGenerator_radial _ _ _ _)
  have H := problem G hc
  simp_rw [he] at H
  exact LocalTest.of_complex H

variable [IsProbabilityMeasure P]

theorem MatrixProblem.interior (problem : MatrixProblem D P ℱ U)
    (h : ∀ X : Frame n, matrixData D (X r) = rowModel B (X r))
    (hn : 2 ≤ n) (hv : InChart V r) (p : ContinuousFrame P ℱ U) (init : ∀ᵐ ω ∂P, U 0 ω = V) :
    InteriorPaths P (massPath (rowPath U r)) (wind (rowPath U r)) := by
  have H := problem.nonexit h hn hv p.paths init
  have hc := (p.lift H).closed r
  refine ⟨hc.radial, hc.angle, ?_⟩
  filter_upwards [H, hc.paths] with ω hω hp
  exact ⟨hp.1, hp.2.1, fun t ht j => ⟨weight_pos _ _ (hω t ht) j, (hp.2.2 t ht j).2⟩⟩

theorem MatrixProblem.equations (problem : MatrixProblem D P ℱ U)
    (h : ∀ X : Frame n, matrixData D (X r) = rowModel B (X r))
    (hn : 2 ≤ n) (hv : InChart V r) (p : ContinuousFrame P ℱ U) (init : ∀ᵐ ω ∂P, U 0 ω = V) :
    AngularEquations B P (massPath (rowPath U r)) (wind (rowPath U r)) := by
  have hp := problem.interior h hn hv p init
  constructor
  · intro j k t ht
    have H := problem.radial h j (fun s => (1 - s) ^ (k + 1)) (by fun_prop)
    exact (H.dynkin (hp.power_test _ j k) t ht.le).hasDerivAt (Ici_mem_nhds ht)
  · intro v
    exact problem.dynkin h hn hv p init (mode_smooth v) (hp.eigen_test v _ _ (angular_mode B v))

omit [IsProbabilityMeasure P] in
theorem matrix_limit (hn : 2 ≤ n) (hv : InChart V r)
    (P : ProbabilityMeasure Ω) (p : ContinuousFrame P ℱ U)
    (init : ∀ᵐ ω ∂(P : Measure Ω), U 0 ω = V) (problem : MatrixProblem D P ℱ U)
    (h : ∀ X : Frame n, matrixData D (X r) = rowModel B (X r)) :
    Tendsto (fun t => P.map (fun ω => t⁻¹ • wind (rowPath U r) t ω)) atTop (𝓝 (limitLaw n)) := by
  have hp := problem.interior h hn hv p init
  have hc := (p.lift (problem.nonexit h hn hv p.paths init)).closed r
  refine angular_limit_of_equations hn (weight_pos V r hv) P hc (a := 0) ?_ hp
    (problem.equations h hn hv p init)
  exact init.mono fun ω hω => ⟨by rw [massPath, rowPath, hω]; rfl, wind_zero _ _⟩

omit [IsProbabilityMeasure P] in
theorem horizontal_matrix_limit (hn : 2 ≤ n) (hv : InChart V r)
    (P : ProbabilityMeasure Ω) (p : ContinuousFrame P ℱ U)
    (init : ∀ᵐ ω ∂(P : Measure Ω), U 0 ω = V) (problem : MatrixProblem horizontalDir P ℱ U) :
    Tendsto (fun t => P.map (fun ω => t⁻¹ • wind (rowPath U r) t ω)) atTop (𝓝 (limitLaw n)) :=
  matrix_limit hn hv P p init problem (fun X => horizontal_data X r)

omit [IsProbabilityMeasure P] in
theorem unitary_matrix_limit (hn : 2 ≤ n) (hv : InChart V r)
    (P : ProbabilityMeasure Ω) (p : ContinuousFrame P ℱ U)
    (init : ∀ᵐ ω ∂(P : Measure Ω), U 0 ω = V) (problem : MatrixProblem direction P ℱ U) :
    Tendsto (fun t => P.map (fun ω => t⁻¹ • wind (rowPath U r) t ω)) atTop (𝓝 (limitLaw n)) :=
  matrix_limit hn hv P p init problem (fun X => unitary_data X r)

end FlagAreas.Geometry
