module

public import FlagAreas.Transport.Selection

/-! Transfer of horizontal transport to the original flag filtration. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Transport

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t T : ℝ} {M : Mesh T} [IsProbabilityMeasure P]

open PathArea Construction.Dyadic

variable [NeZero n] {a : ℝ → ℕ → ℕ}
open Immersion FlagAreas.Normal

omit [IsProbabilityMeasure P] in
theorem continuous (p : Diffusion P ℱ X)
    (hr : ∀ᵐ w ∂P.map (Affine.flags X), Regular (fun t => raw a t w)) :
    ContinuousFrame P ℱ (run a X) := by
  constructor
  · intro t i j
    exact (continuous_subtypeVal.matrix_elem i j).measurable.comp ((lift_past a).adapted p t)
  · intro t _ i j
    exact (continuous_subtypeVal.matrix_elem i j).measurable.comp ((lift_meas a t).comp p.meas)
  filter_upwards [ae_of_ae_map p.meas.aemeasurable hr] with ω hw
  exact (@PathArea.Regular.continuous (Frame n) _ _ (Strong.frameComplete n) _ hw).congr
    fun t ht => by simp only [run,Function.comp_apply,lift,max_eq_left (show 0 ≤ t from ht)]

theorem test {f : Frame n → ℂ} (hf : Continuous f) (a : ℝ → ℕ → ℕ) :
    Past (fun t z => f (lift a t z)) :=
  ⟨fun t => hf.measurable.comp ((lift_past a).1 t),
    fun t v w he => congrArg f ((lift_past a).2 t v w he)⟩

omit [IsProbabilityMeasure P] in
theorem reads (p : ContinuousFrame P ℱ U)
    (he : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → run a X t x = U t x)
    (f : Frame n → ℂ) {g : Frame n → ℂ} (hg : Continuous g) :
    Reads P X (fun t z => f (lift a t z)) (fun t z => g (lift a t z))
      (fun t x => f (U t x)) (fun t x => g (U t x)) := by
  filter_upwards [p.paths,he] with x hx h
  exact ⟨hg.comp_continuousOn hx,fun t ht =>
    ⟨congrArg f (h t ht),congrArg g (h t ht)⟩⟩

variable {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 k} {V : ℝ → Γ → Frame n}

theorem transfer (p : Diffusion P ℱ X) (q : ContinuousFrame Q 𝒢 V)
    (hq : MatrixProblem horizontalDir Q 𝒢 V)
    (hi : P.map (X 0) = Q.map (projection V 0))
    (he : ∀ᵐ y ∂Q, Regular (fun t => raw a t (Affine.flags (projection V) y)) ∧
      ∀ t, 0 ≤ t → run a (projection V) t y = V t y) :
    ContinuousFrame P ℱ (run a X) ∧ MatrixProblem horizontalDir P ℱ (run a X) := by
  have d := Normal.project q hq (.inr rfl)
  have hc : ∀ᵐ w ∂P.map (Affine.flags X), Regular (fun t => raw a t w) := by
    rw [p.law d hi]
    apply (ae_map_iff d.meas.aemeasurable (@PathArea.measurable_regular (Frame n) _ _ _ (Normal.frameMeasurable n)
      (Normal.frameBorel n) (Normal.frameCountable n) (raw a)
      (fun t _ => raw_meas a t))).mpr
    exact he.mono fun _ hw => hw.1
  have c := continuous p hc
  refine ⟨c,?_⟩
  intro F hf
  let f (W : Frame n) := F W
  have cf : Continuous f := hf.continuous.comp continuous_subtypeVal
  have cg := matrixOperator_continuous horizontalDir hf
  exact Immersion.transfer p d hi (test cf a) (test cg a)
    (reads c (.of_forall fun _ _ _ => rfl) f cg)
    (reads q (he.mono fun _ hw => hw.2) f cg) (hq F hf) (q.bounded _ hf)


theorem projection_eq (p : Diffusion P ℱ X) (q : ContinuousFrame Q 𝒢 V)
    (hq : MatrixProblem horizontalDir Q 𝒢 V)
    (hi : P.map (X 0) = Q.map (projection V 0))
    (he : ∀ᵐ y ∂Q, ∀ t, 0 ≤ t → run a (projection V) t y = V t y)
    (hc : ContinuousFrame P ℱ (run a X)) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → projection (run a X) t ω = X t ω := by
  have d := Normal.project q hq (.inr rfl)
  have E (t : ℝ) (ht : 0 ≤ t) : projection (run a X) t =ᵐ[P] X t := by
    have H : ∀ᵐ w ∂P.map (Affine.flags X), flag (lift a t w) = w t.toNNReal := by
      rw [p.law d hi]
      apply (ae_map_iff d.meas.aemeasurable (measurableSet_eq_fun
        ((flag_measurable n).comp (lift_meas a t)) (measurable_pi_apply _))).mpr
      filter_upwards [he] with y hy
      change flag (run a (projection V) t y) = projection V t.toNNReal y
      rw [hy t ht,Real.coe_toNNReal _ ht]
      rfl
    filter_upwards [ae_of_ae_map p.meas.aemeasurable H] with ω hw
    simpa only [Affine.flags,Real.coe_toNNReal _ ht] using! hw
  have H (k j : ℕ) := E (point k j) (by unfold point; positivity)
  filter_upwards [hc.paths,p.paths,ae_all_iff.mpr fun k => ae_all_iff.mpr (H k)] with ω hx hy he t ht
  have hs : Tendsto (fun k => sample k t) atTop (𝓝[Ici 0] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨Construction.sample_limit ht,
      .of_forall fun k => (sample_bounds k ht).1.1⟩
  apply tendsto_nhds_unique (((flag_continuous n).comp_continuousOn hx t ht).tendsto.comp hs)
  exact ((hy t ht).tendsto.comp hs).congr fun k => (he k (idx k t)).symm

end FlagAreas.Transport
