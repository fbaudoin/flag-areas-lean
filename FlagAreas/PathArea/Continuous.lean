module

public import FlagAreas.PathArea.Transfer
public import FlagAreas.Construction.Solution

/-! A common area functional with continuous paths for both matrix constructions. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open FlagAreas.Construction FlagAreas.Construction.Dyadic FlagAreas.Symmetry
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.PathArea

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n}
    {r : Fin n} {T : ℝ}

variable {V : Frame n}

structure AreaLaw (μ : ProbabilityMeasure (Paths n)) (r : Fin n) (a : Selection n)
    : Prop extends Realizes μ r a where
  limit : Tendsto (fun t => μ.map (fun w => t⁻¹ • area a r t w)) atTop (𝓝 (limitLaw n))

theorem scale_map (p : ContinuousFrame P ℱ U) (r : Fin n) (a : Selection n) (t : ℝ) :
    (P.map (flagPath U)).map (fun w => t⁻¹ • area a r t w) =
      P.map (fun x => t⁻¹ • area a r t (flagPath U x)) :=
  Measure.map_map ((area_meas a r t).const_smul t⁻¹) (flagPath_meas p)

theorem reference (hn : 2 ≤ n) (hv : InChart V r)
    (P : ProbabilityMeasure Ω) (p : ContinuousFrame P ℱ U)
    (init : ∀ᵐ x ∂(P : Measure _), U 0 x = V) (hp : MatrixProblem horizontalDir P ℱ U) :
    ∃ a : Selection n, AreaLaw (P.map (flagPath U)) r a := by
  obtain ⟨hs,hl⟩ := horizontal_partition_limit hn hv P p init hp
  have hc := (hp.lift (fun X => horizontal_data X r) hn hv p init).1.paths
  obtain ⟨a,ha,he⟩ := realize p hs (hc.mono fun _ hx => hx.2)
  refine ⟨a,ha,hl.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  apply Subtype.ext
  change (P : Measure Ω).map _ = ((P : Measure Ω).map (flagPath U)).map _
  rw [scale_map p]
  exact Measure.map_congr (he.mono fun x hx => congrArg (t⁻¹ • ·) (hx t ht).symm)

universe u

theorem common_area (hn : 2 ≤ n) (hv : InChart V r) :
    ∃ (μ : ProbabilityMeasure (Paths n)) (a : Selection n), AreaLaw μ r a ∧
      ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}, (D = direction ∨ D = horizontalDir) →
        ContinuousFrame P ℱ U → MatrixProblem D P ℱ U →
        P.map (projection U 0) = Measure.dirac (flag V) →
        P.map (flagPath U) = μ := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨Q,Y,q,i,hq⟩ := matrix_solution V horizontalDir_skew
  obtain ⟨a,ha⟩ := reference hn hv Q q i hq
  refine ⟨Q.map (flagPath Y),a,ha,?_⟩
  intro Ω m P hP ℱ U D hd p hp h0
  rw [ProbabilityMeasure.toMeasure_map]
  apply projected_law hd (Or.inr rfl) p hp q hq
  have he : projection Y 0 =ᵐ[(Q : Measure _)] fun _ => flag V :=
    i.mono fun _ hx => congrArg flag hx
  rw [Measure.map_congr he,h0]
  simp

/-- A common measurable function of the flag path gives an adapted area process
with almost surely continuous trajectories for either frame construction.
Only the initial flag is specified. -/
theorem continuous_area_limit (hn : 2 ≤ n) (hv : InChart V r)
    (P : ProbabilityMeasure Ω) {D : Directions n} (hd : D = direction ∨ D = horizontalDir)
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (hi : ∀ᵐ x ∂(P : Measure Ω), projection U 0 x = flag V) :
    ∃ A : ℝ → Ω → State n, (∀ t, Measurable (A t)) ∧
      (∀ t : ℝ≥0, Measurable[ℱ t] (A t)) ∧ (∀ᵐ x ∂(P : Measure Ω), Continuous (fun t => A t x)) ∧
      AllSums P r (flagCoordinates (projection U) r) A ∧
      Tendsto (fun t => P.map (fun x => t⁻¹ • A t x)) atTop (𝓝 (limitLaw n)) := by
  obtain ⟨μ,a,h,hμ⟩ := common_area hn hv
  have he : (P : Measure Ω).map (projection U 0) = Measure.dirac (flag V) := by
    have hi' : projection U 0 =ᵐ[(P : Measure Ω)] fun _ => flag V := hi
    rw [Measure.map_congr hi']
    simp
  have hl := hμ hd p hp he
  have hr := h.toRealizes
  rw [← hl] at hr
  obtain ⟨hc,hs⟩ := hr.read p
  refine ⟨fun t x => area a r t (flagPath U x), fun t =>
    (area_meas a r t).comp (flagPath_meas p), area_adapted a r p, hc, hs, h.limit.congr' ?_⟩
  filter_upwards with t
  apply Subtype.ext
  change (μ : Measure (Paths n)).map _ = (P : Measure Ω).map _
  rw [← hl,scale_map p]

end FlagAreas.PathArea
