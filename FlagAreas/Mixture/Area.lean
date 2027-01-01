module

public import FlagAreas.Mixture.Horizontal

/-! Stochastic areas from random initial flags, including stationary starts. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Mixture

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

open FlagAreas.Normal Area PathArea Symmetry FlagAreas.Construction

theorem chart_event (r : Fin n) : MeasurableSet {V : Frame n | InChart V r} := by
  simp only [InChart,ofPred_forall]
  exact MeasurableSet.iInter fun j =>
    (measurableSet_eq_fun (continuous_subtypeVal.matrix_elem r j).measurable measurable_const).compl

theorem area_limit (hn : 2 ≤ n) (P : ProbabilityMeasure Ω) (p : FlagDiffusion P ℱ r X) :
    ∃ a : Selection n, let A := Affine.functional a r X
      (∀ t, Measurable (A t)) ∧ (∀ t : ℝ≥0, Measurable[ℱ t] (A t)) ∧
      (∀ᵐ x ∂(P : Measure Ω), Continuous (fun t => A t x)) ∧
      AllSums P r (flagCoordinates X r) A ∧
      Tendsto (fun t => P.map (fun x => t⁻¹ • A t x)) atTop (𝓝 (limitLaw n)) := by
  have : NeZero n := ⟨by omega⟩
  let L := Affine.lift r X
  have pl : ContinuousFrame (P : Measure _) ℱ L := Affine.lift_cont p
  let μ := (P : Measure _).map (L 0)
  have hm := Normal.observed pl le_rfl
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hv : ∀ᵐ V ∂μ, InChart V r :=
    (ae_map_iff hm.aemeasurable (chart_event r)).mpr
      ((Affine.lift_spec p).mono fun _ hx => (hx 0 le_rfl).1)
  obtain ⟨Q,U,q,hi,hq,hc⟩ := matrix_solution_continuous (1 : Frame n) horizontalDir_skew
  have d := Normal.project (motion_cont μ q) (motion_problem μ q hq hc) (.inr rfl)
  let R := μ.prod (Q : Measure (Sample n))
  have he : (P : Measure _).map (X 0) = R.map (projection (motion U) 0) := by
    have H : R.map (motion U 0) = μ := motion_initial hi
    change _ = R.map (flag ∘ motion U 0)
    rw [← Measure.map_map (Normal.flag_measurable n) (Normal.observed (motion_cont μ q) le_rfl),H]
    unfold μ
    rw [Measure.map_map (Normal.flag_measurable n) hm]
    exact Measure.map_congr ((Affine.lift_spec p).mono fun _ hx => (hx 0 le_rfl).2.1.symm)
  have hl : (P : Measure _).map (flagPath L) = R.map (flagPath (motion U)) := by
    have g : Normal.Diffusion P ℱ (projection L) :=
      ⟨fun t => (flag_adapted pl t.val_nonneg).mono (ℱ.mono Real.toNNReal_coe.le) le_rfl,
       pl.paths.mono fun _ hx => (Normal.flag_continuous n).comp_continuousOn hx,
       Normal.from_lift (Affine.problem p) (.of_forall fun _ _ _ => rfl)⟩
    apply g.law d
    exact (Measure.map_congr ((Affine.lift_spec p).mono fun _ hx => (hx 0 le_rfl).2.1)).trans he
  obtain ⟨a,ha⟩ := horizontal_reference hn hv q hi hq hc
  have H := ha.toRealizes
  change Realizes (R.map (flagPath (motion U))) r a at H
  rw [← hl] at H
  obtain ⟨hm,had,hc,hs⟩ := Affine.read p H
  refine ⟨a,hm,had,hc,hs,ha.limit.congr' ?_⟩
  filter_upwards with t
  apply Subtype.ext
  change (R.map (flagPath (motion U))).map _ = _
  rw [← hl,scale_map pl]
  rfl

/-- Start measuring the area after any fixed positive delay. The original
distribution is unrestricted and may be supported on the chart boundary. -/
theorem delayed_area (hn : 2 ≤ n) (P : ProbabilityMeasure Ω) (p : Diffusion P ℱ X)
    (r : Fin n) (s : ℝ≥0) (hs : 0 < s) :
    ∃ a : Selection n, let A := Affine.functional a r (after s X)
      (∀ t, Measurable (A t)) ∧ (∀ t : ℝ≥0, Measurable[ℱ (s+t)] (A t)) ∧
      (∀ᵐ x ∂(P : Measure Ω), Continuous (fun t => A t x)) ∧
      AllSums P r (flagCoordinates (after s X) r) A ∧
      Tendsto (fun t => P.map (fun x => t⁻¹ • A t x)) atTop (𝓝 (limitLaw n)) :=
  Mixture.area_limit hn P (p.affine_after r s hs)

end FlagAreas.Mixture
