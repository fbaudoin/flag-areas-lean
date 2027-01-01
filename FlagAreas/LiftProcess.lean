module

public import FlagAreas.Geometry.Lift

/-! Measurable winding paths for a specified row of a frame process. -/

open Filter Topology MeasureTheory Complex Set
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Geometry

variable {n : ℕ} {Ω : Type*}

def wind (Z : ℝ → Ω → Row n) (t : ℝ) (ω : Ω) : State n :=
  WithLp.toLp 2 (fun j => increment (fun s => Z s ω j) (max t 0))

@[simp] theorem wind_zero (Z : ℝ → Ω → Row n) (ω : Ω) : wind Z 0 ω = 0 := by
  ext j
  simp [wind]

variable [m : MeasurableSpace Ω] {Z : ℝ → Ω → Row n}

theorem wind_measurable (t : ℝ) (hm : ∀ s ∈ Icc 0 (max t 0), ∀ j,
    Measurable (fun ω => Z s ω j)) : Measurable (wind Z t) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable.comp
  apply Measurable.of_eval
  intro j
  exact increment_measurable (Z := fun s ω => Z s ω j) (le_max_right t 0)
    (fun s hs => hm s hs j)

theorem wind_adapted {ℱ : Filtration ℝ≥0 m}
    (hm : ∀ (t : ℝ≥0) j, Measurable[ℱ t] (fun ω => Z t ω j)) (t : ℝ≥0) :
    Measurable[ℱ t] (wind Z t) := by
  refine wind_measurable (m := ℱ t) _ fun s hs j => ?_
  have hst : (⟨s, hs.1⟩ : ℝ≥0) ≤ t :=
    NNReal.coe_le_coe.mp (hs.2.trans_eq (max_eq_left t.2))
  exact (hm _ j).mono (ℱ.mono hst) le_rfl

omit m in
theorem wind_continuous (ω : Ω) (hc : ∀ j, ContinuousOn (fun s => Z s ω j) (Ici 0))
    (hn : ∀ t, 0 ≤ t → ∀ j, Z t ω j ≠ 0) : ContinuousOn (fun t => wind Z t ω) (Ici 0) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp_continuousOn
  apply continuousOn_pi.mpr
  intro j
  exact (increment_continuous (hc j) (fun t ht => hn t ht j)).comp
    (continuous_id.max continuous_const).continuousOn (fun t _ => le_max_right t 0)

variable {P : Measure Ω} {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n}
    {V : Frame n} {r : Fin n} {D : Directions n} {B : Cov n}

/-- Entrywise adaptedness and almost sure continuity of a unitary process. -/
structure ContinuousFrame (P : Measure Ω) (ℱ : Filtration ℝ≥0 m)
    (U : ℝ → Ω → Frame n) : Prop where
  entry : ∀ (t : ℝ≥0) i j, Measurable[ℱ t] fun ω => U t ω i j
  negative : ∀ t : ℝ, t < 0 → ∀ i j, Measurable fun ω => U t ω i j
  paths : ∀ᵐ ω ∂P, ContinuousOn (fun t => U t ω) (Ici 0)

theorem ContinuousFrame.lift (p : ContinuousFrame P ℱ U)
    (hc : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → InChart (U t ω) r) :
    FramePaths P U (wind (rowPath U r)) := by
  have hm (t : ℝ) (i j : Fin n) : Measurable fun ω => U t ω i j := by
    rcases lt_or_ge t 0 with ht | ht
    · exact p.negative t ht i j
    · exact (p.entry ⟨t, ht⟩ i j).mono (ℱ.le _) le_rfl
  refine ⟨hm, fun t => wind_measurable _ (fun s _ j => hm s r j), ?_⟩
  filter_upwards [p.paths, hc] with ω h hω
  have hU : Continuous (fun X : Frame n => (X : Mat n)) := continuous_subtypeVal
  exact ⟨h, wind_continuous ω (fun j => (hU.matrix_elem r j).comp_continuousOn h) hω⟩

theorem MatrixProblem.lift [IsProbabilityMeasure P] (problem : MatrixProblem D P ℱ U)
    (h : ∀ X : Frame n, matrixData D (X r) = rowModel B (X r))
    (hn : 2 ≤ n) (hv : InChart V r) (p : ContinuousFrame P ℱ U) (init : ∀ᵐ ω ∂P, U 0 ω = V) :
    FramePaths P U (wind (rowPath U r)) ∧
      ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → ∀ j, (‖U t ω r j‖ : ℂ) *
        cexp (↑(Complex.arg (V r j) + wind (rowPath U r) t ω j) * I) = U t ω r j := by
  have H := problem.nonexit h hn hv p.paths init
  refine ⟨p.lift H, ?_⟩
  filter_upwards [p.paths, H, init] with ω hp hc h0
  intro t ht j
  have hU : Continuous (fun X : Frame n => (X : Mat n)) := continuous_subtypeVal
  have he := increment_phase (z := fun s => U s ω r j) ((hU.matrix_elem r j).comp_continuousOn hp)
    (fun s hs => hc s hs j) ht
  rw [h0] at he
  simpa only [wind, rowPath, max_eq_left ht, WithLp.ofLp_toLp] using he

end FlagAreas.Geometry
