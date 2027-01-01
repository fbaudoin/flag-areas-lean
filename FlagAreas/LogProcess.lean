module

public import FlagAreas.Geometry.Branches

/-! The continuous logarithm as an adapted state for selecting branches. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Patching
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Geometry

variable {n : ℕ} {Ω : Type*}

def initialAngles (V : Frame n) (r : Fin n) : Coord n := fun j => Complex.arg (V r j)

def logState (a : Coord n) (Z : ℝ → Ω → Row n) (t : ℝ) (ω : Ω) : Row n :=
  fun j => ↑(Real.log ‖Z t ω j‖) + ↑(a j + wind Z t ω j) * I

theorem logState_angles (a : Coord n) (Z : ℝ → Ω → Row n) (t : ℝ) (ω : Ω) :
    angles a (logState a Z t ω) = (wind Z t ω : Coord n) := by
  funext j
  simp [logState, angles]

variable [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n}
    {r : Fin n} {D : Directions n} {B : Cov n}

theorem ContinuousFrame.observed (p : ContinuousFrame P ℱ U) (r : Fin n) (a : Coord n) :
    Observed ℱ (logState a (rowPath U r)) := by
  intro t ht
  have H (s : ℝ≥0) (j : Fin n) : Measurable[ℱ s] (fun ω => rowPath U r s ω j) :=
    p.entry s r j
  have he := wind_adapted H t.toNNReal
  have h := H t.toNNReal
  rw [Real.coe_toNNReal _ ht] at he h
  let _ := ℱ t.toNNReal
  refine Measurable.of_eval fun j => ?_
  have hw := (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).measurable.comp he
  exact ((h j).norm.log.complex_ofReal).add
    (((measurable_const.add hw).complex_ofReal).mul_const _)

theorem MatrixProblem.log_paths [IsProbabilityMeasure P] (problem : MatrixProblem D P ℱ U)
    (h : ∀ X : Frame n, matrixData D (X r) = rowModel B (X r))
    (hn : 2 ≤ n) (hv : InChart V r) (p : ContinuousFrame P ℱ U) (init : ∀ᵐ ω ∂P, U 0 ω = V) :
    let L := logState (initialAngles V r) (rowPath U r)
    ∀ᵐ ω ∂P, ContinuousOn (fun t => L t ω) (Ici 0) ∧
      ∀ t, 0 ≤ t → rowExp (L t ω) = U t ω r := by
  obtain ⟨hl, he⟩ := problem.lift h hn hv p init
  have hU : Continuous (fun X : Frame n => (X : Mat n)) := continuous_subtypeVal
  filter_upwards [hl.paths, he, problem.nonexit h hn hv p.paths init] with ω hω h' hne
  constructor
  · apply continuousOn_pi.mpr
    intro j
    have hc := (((hU.matrix_elem r j).comp_continuousOn hω.1).norm).log
      (fun t ht => norm_ne_zero_iff.mpr (hne t ht j))
    have hw := (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp_continuousOn hω.2
    exact hc.ofReal.add ((continuousOn_const.add hw).ofReal.mul continuousOn_const)
  · intro t ht
    funext j
    simp only [rowExp, logState, initialAngles, Complex.exp_add, ← Complex.ofReal_exp,
      rowPath, Real.exp_log (norm_pos_iff.mpr (hne t ht j))]
    exact h' t ht j

end FlagAreas.Geometry
