module

public import FlagAreas.TwoPoint.Flag

/-! Restarting matrix solutions and their continuous arguments. -/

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

def tailPath {α : Type*} (s : ℝ≥0) (U : ℝ → Ω → α) (t : ℝ) := U (s+t)

omit [IsProbabilityMeasure P] in
theorem tail_cont (p : ContinuousFrame P ℱ U) (s : ℝ≥0) :
    ContinuousFrame P (Normal.later ℱ s) (tailPath s U) := by
  constructor
  · intro t i j
    exact p.entry (s+t) i j
  · intro t _ i j
    rcases lt_or_ge (s+t) 0 with ht|ht
    · exact p.negative _ ht i j
    exact (p.entry ⟨_,ht⟩ i j).mono (ℱ.le _) le_rfl
  filter_upwards [p.paths] with x hx
  exact hx.comp (f := fun t : ℝ => s+t) (by fun_prop) fun _ ht => add_nonneg s.val_nonneg ht

theorem tail_problem {D : Directions n} (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem D P ℱ U) (s : ℝ≥0) :
    MatrixProblem D P (Normal.later ℱ s) (tailPath s U) := by
  intro F hf
  have hc : Continuous (fun V : Frame n => F V) := hf.continuous.comp continuous_subtypeVal
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hm : Measurable[ℱ s] (U s) := by
    have h := p.entry s
    let _ := ℱ s
    exact (Normal.entry_embedding n).measurable_comp_iff.mp
      (Measurable.of_eval fun i => Measurable.of_eval fun j => h i j)
  exact Normal.restart s (hp F hf) (hc.measurable.comp hm).stronglyMeasurable
    ((integrable_const C).mono' (hc.measurable.comp
      (Normal.observed p s.val_nonneg)).aestronglyMeasurable (.of_forall fun _ => hC _ trivial))
    (p.paths.mono fun _ hx => (matrixOperator_continuous D hf).comp_continuousOn hx)

theorem increment_tail {z : ℝ → ℂ} (hc : ContinuousOn z (Ici 0))
    (hn : ∀ s, 0 ≤ s → z s ≠ 0) (s : ℝ≥0) (ht : 0 ≤ t) :
    increment (fun v => z (s+v)) t = increment z (s+t) - increment z s := by
  obtain ⟨L,hL,_,he⟩ := log_lift hc hn
  have hs := s.coe_nonneg
  have H (v : ℝ) (hv : 0 ≤ v) := increment_eq hv hL.continuousOn
    (fun w hw => show Complex.exp (L w) = z w from he w hw.1)
  have hc' : Continuous (fun v : ℝ => L (s+v)) := by fun_prop
  rw [H _ (add_nonneg hs ht),H _ hs,increment_eq ht hc'.continuousOn
    (fun w hw => he _ (add_nonneg hs hw.1)),add_zero]
  ring

end FlagAreas.TwoPoint
