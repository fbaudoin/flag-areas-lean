module

public import FlagAreas.Construction.FrameControl
public import FlagAreas.Geometry.SmoothMatrix

/-! Existence for the matrix martingale problem with skew directions. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator BigOperators

@[expose] public noncomputable section

namespace FlagAreas.Construction

variable {n : ℕ} {D : Directions n}

theorem solution {S I : Type*} [Fintype I] [Nonempty I] [MetricSpace S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S] (a : S) {J : ℕ → S → I → S}
    {q : S → S → ℝ} {C : ℝ} (b : Control J q C) :
    ∃ (P : ProbabilityMeasure (Raw ℝ S)) (Y : ℝ → Raw ℝ S → S),
      Version P Y ∧ (∀ᵐ ω ∂(P : Measure _), Y 0 ω = a) ∧
      ∀ F G : S → ℂ, Continuous F → Continuous G →
        (∀ L : ℂ →L[ℝ] ℝ, Consistent J (L ∘ F) (L ∘ G)) →
        LocalTest P (history P) (fun t x => F (Y t x)) (fun t x => G (Y t x)) := by
  obtain ⟨P,l,hl,h⟩ := limit_exists a J
  obtain ⟨Y,hv⟩ := h.version b
  refine ⟨P,Y,hv,?_,fun _ _ => h.complex_test b hv⟩
  filter_upwards [h.initial, hv.eq 0 le_rfl] with x hx hy
  exact hy.symm.trans hx

abbrev Sample (n : ℕ) := Raw ℝ (Frame n)

/-- The constructed version is continuous on every sample path. -/
theorem matrix_solution_continuous [NeZero n] (V : Frame n) (hD : ∀ i j, Skew (D i j)) :
    ∃ (P : ProbabilityMeasure (Sample n)) (Y : ℝ → Sample n → Frame n),
      ContinuousFrame (P : Measure (Sample n)) (history (P : Measure (Sample n))) Y ∧
      (∀ᵐ ω ∂(P : Measure _), Y 0 ω = V) ∧
      MatrixProblem D (P : Measure (Sample n)) (history (P : Measure (Sample n))) Y ∧
      (∀ x, ContinuousOn (fun t => Y t x) (Ici 0)) := by
  have hc : CompactSpace (Frame n) := inferInstance
  obtain ⟨C,b⟩ := frame_control hD
  let _ : MeasurableSpace (Frame n) := borel _
  have hb : BorelSpace (Frame n) := ⟨rfl⟩
  obtain ⟨P,Y,hv,h0,ht⟩ := @solution (Frame n) (Choice n) _ _ _ hc _ hb V _ _ _ b
  refine ⟨P,Y,?_,h0,?_,hv.cont⟩
  · have hm (i j : Fin n) : Continuous (fun W : Frame n => W i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtypeVal)
    refine ⟨?_,?_,ae_of_all _ hv.cont⟩
    · intro t i j
      exact (hm i j).measurable.comp
        (@Version.adapted (Frame n) _ _ _ _ hb _ hv t t.val_nonneg le_rfl)
    · intro t _ i j
      exact (hm i j).measurable.comp (hv.meas t)
  · intro F hF
    exact ht (fun W => F W) (matrixOperator D F) (hF.continuous.comp continuous_subtypeVal)
      (matrixOperator_continuous D hF) (jump_consistent hD hF)

/-- A solution starting at an arbitrary deterministic frame. -/
theorem matrix_solution [NeZero n] (V : Frame n) (hD : ∀ i j, Skew (D i j)) :
    ∃ (P : ProbabilityMeasure (Sample n)) (Y : ℝ → Sample n → Frame n),
      ContinuousFrame (P : Measure (Sample n)) (history (P : Measure (Sample n))) Y ∧
      (∀ᵐ ω ∂(P : Measure _), Y 0 ω = V) ∧
      MatrixProblem D (P : Measure (Sample n)) (history (P : Measure (Sample n))) Y := by
  obtain ⟨P,Y,p,h0,h,_⟩ := matrix_solution_continuous V hD
  exact ⟨P,Y,p,h0,h⟩

end FlagAreas.Construction
