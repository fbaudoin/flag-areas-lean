module

public import FlagAreas.Manuscript.Stopping

/-! The future flag and its area from the stopped horizontal frame and
the independent multiplicative increments. -/

open Filter Topology MeasureTheory Set ProbabilityTheory FlagAreas.Geometry FlagAreas.Area
open FlagAreas.Normal FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Manuscript

variable {n : ℕ} {Ω E : Type*} [m : MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {r : Fin n}
    {U : ℝ → Ω → Frame n} {A : ℝ → Ω → State n} {B : Noise n Ω}

abbrev Lifted (n : ℕ) := Frame n × State n

def move (z : Lifted n) (w : Strong.Trajectory n) (t : ℝ≥0) : Frame n := z.1 * w.1 t

def flow (r : Fin n) (t : ℝ≥0) (p : Lifted n × Strong.Trajectory n) : Lifted n :=
  (move p.1 p.2 t,p.1.2 + Berger.liftTrace (fun u => move p.1 p.2 u r) t)

theorem flow_meas (r : Fin n) (t : ℝ≥0) : Measurable (flow r t) := by
  have H (s : ℝ≥0) : Measurable (fun p : Lifted n × Strong.Trajectory n => move p.1 p.2 s) :=
    measurable_fst.fst.mul ((measurable_pi_apply s).comp measurable_snd.fst)
  have he : Measurable (fun V : Frame n => V r) :=
    Measurable.of_eval fun j => (continuous_subtypeVal.matrix_elem r j).measurable
  have hm := Measurable.of_eval fun s => he.comp (H s)
  exact (H t).prodMk (measurable_fst.snd.add
    ((measurable_pi_apply t).comp (Berger.lift_meas.comp hm)))

omit m [IsProbabilityMeasure P] in
theorem flow_eq (r : Fin n) (s t : ℝ≥0) (ω : Ω)
    (hc : ContinuousOn (fun u => U u ω) (Ici 0))
    (hi : ∀ u, 0 ≤ u → InChart (U u ω) r)
    (he : ∀ u, 0 ≤ u → A u ω = wind (rowPath U r) u ω) (B : Noise n Ω) :
    flow r t ((U s ω,A s ω),Strong.shifted U B s ω) = (U (s+t) ω,A (s+t) ω) := by
  have h (u : ℝ≥0) : move (U s ω,A s ω) (Strong.shifted U B s ω) u = U (s+u) ω := by
    simp [move,Strong.shifted,Strong.joint,Strong.relative]
  have hw : (fun u => move (U s ω,A s ω) (Strong.shifted U B s ω) u r) =
      Berger.tracePath (rowPath (TwoPoint.tailPath s U) r) ω := by
    funext u
    rw [h]
    rfl
  rw [flow,h,hw,Berger.lift_trace,TwoPoint.wind_tail r U ω hc hi s t.coe_nonneg,
    TwoPoint.change,← he _ (add_nonneg s.coe_nonneg t.coe_nonneg),← he _ s.coe_nonneg,
    add_sub_cancel]

def readFlow (r : Fin n) (f : Lifted n → E) (g : E → Lifted n) (t : ℝ≥0)
    (p : E × Strong.Trajectory n) := f (flow r t (g p.1,p.2))

theorem readFlow_meas (r : Fin n) {f : Lifted n → E} {g : E → Lifted n}
    (hf : Measurable f) (hg : Measurable g) (t : ℝ≥0) :
    Measurable (readFlow r f g t) :=
  hf.comp ((flow_meas r t).comp ((hg.comp measurable_fst).prodMk measurable_snd))

def StrongTransition (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (Z : ℝ → Ω → E)
    (K : ℝ≥0 → Kernel E E) :=
  ∀ (τ : Ω → ℝ≥0) (D : Set Ω), Known ℱ τ univ → Known ℱ τ D → ∀ t : ℝ≥0,
    (P.restrict D).map (fun ω => Z (τ ω+t) ω) =
      ((P.restrict D).map (fun ω => Z (τ ω) ω)).bind (K t)

theorem projected_transition [NeZero n] (p : ContinuousFrame P ℱ U)
    (q : MatrixProblem horizontalDir P ℱ U)
    (hi : ∀ᵐ ω ∂P, ∀ u, 0 ≤ u → InChart (U u ω) r)
    (he : ∀ᵐ ω ∂P, ∀ u, 0 ≤ u → A u ω = wind (rowPath U r) u ω)
    (ha : ∀ s : ℝ≥0, Measurable[ℱ s] (A s))
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun s => A s ω) (Ici 0))
    {Z : ℝ → Ω → E} {f : Lifted n → E} {g : E → Lifted n}
    (hf : Measurable f) (hg : Measurable g)
    (hz : ∀ᵐ ω ∂P, ∀ s, 0 ≤ s → f (U s ω,A s ω) = Z s ω ∧ ∀ t w,
      f (flow r t (g (Z s ω),w)) = f (flow r t ((U s ω,A s ω),w))) :
    ∃ K : ℝ≥0 → Kernel E E, (∀ t, IsMarkovKernel (K t)) ∧ StrongTransition P ℱ Z K := by
  obtain ⟨B,h⟩ := Driver.horizontal p q
  let R := Strong.joint (Strong.relative U 0) (Strong.future 0 B)
  have hr : Measurable R := by
    have H := Strong.shifted_meas p h.drivers 0
    rw [Strong.shifted,Real.toNNReal_zero] at H
    exact H
  let ν := P.map R
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr
    inferInstance
  let L := Kernel.const E ν
  refine ⟨fun t => update L _ (readFlow_meas r hf hg t),fun _ => inferInstance,?_⟩
  intro τ D ht hd t
  have H {C : Set Ω} (hC : Known ℱ τ C) := Strong.stopping h horizontalDir_skew (horizontal_diagonal n) (horizontal_correction n) ht hC
  have hm (s : ℝ≥0) : Measurable[ℱ s] (fun ω => (U s ω,A s ω)) := by
    refine Measurable.prodMk ?_ (ha s)
    apply (entry_embedding n).measurable_comp_iff.mp
    have hU := p.entry s
    let _ := ℱ s
    exact Measurable.of_eval fun i => Measurable.of_eval fun j => hU i j
  have ct := (p.paths.and hc).mono fun _ e => e.1.prodMk e.2
  let : BorelSpace (Frame n) := ⟨rfl⟩
  have complete (T : Type) [MetricSpace T] [CompleteSpace T] :
      TopologicalSpace.IsCompletelyMetrizableSpace T := inferInstance
  have cm : TopologicalSpace.IsCompletelyMetrizableSpace (Frame n) :=
    @complete (Frame n) _ (Strong.frameComplete n)
  have cp (T S : Type) [TopologicalSpace T] [TopologicalSpace S]
      [TopologicalSpace.IsCompletelyMetrizableSpace T] [TopologicalSpace.IsCompletelyMetrizableSpace S] :
      TopologicalSpace.IsCompletelyMetrizableSpace (T × S) := inferInstance
  have law := @stopped_product Ω (Frame n × State n) m P ℱ τ D _ _ inferInstance inferInstance
    (@cp (Frame n) (State n) _ _ cm inferInstance) inferInstance (fun s ω => (U s ω,A s ω))
    inferInstance ht hd hm ct E _ f hf _ _ _ ν inferInstance (H hd).1 (fun _ hD => (H hD).2)
  have hmz : AEMeasurable (fun ω => f (U (τ ω) ω,A (τ ω) ω)) P :=
    hf.comp_aemeasurable (Strong.random_meas ht (fun s hs => by
      have H' := (hm s.toNNReal).mono (ℱ.le _) le_rfl
      rw [Real.coe_toNNReal _ hs] at H'
      exact H') ct)
  have eq := congrArg (Measure.map (readFlow r f g t)) law
  rw [AEMeasurable.map_map_of_aemeasurable (readFlow_meas r hf hg t).aemeasurable
    (hmz.prodMk (H hd).1).restrict,map_compProd _ _ _ (readFlow_meas r hf hg t)] at eq
  have e : (fun ω => f (U (τ ω) ω,A (τ ω) ω)) =ᵐ[P.restrict D] fun ω => Z (τ ω) ω :=
    ae_restrict_of_ae (hz.mono fun ω hω => (hω _ (τ ω).coe_nonneg).1)
  rw [Measure.map_congr e] at eq
  refine (Measure.map_congr (ae_restrict_of_ae ?_)).trans eq
  filter_upwards [hz,hi,he,p.paths] with ω hω hw ew cw
  simp only [Function.comp_apply,readFlow,(hω _ (τ ω).coe_nonneg).1,(hω _ (τ ω).coe_nonneg).2 t (Strong.shifted U B (τ ω) ω),
    flow_eq r (τ ω) t ω cw hw ew B]
  exact (hω _ (add_nonneg (τ ω).coe_nonneg t.coe_nonneg)).1.symm

theorem flow_transition [NeZero n] (p : ContinuousFrame P ℱ U)
    (q : MatrixProblem horizontalDir P ℱ U)
    (hi : ∀ᵐ ω ∂P, ∀ u, 0 ≤ u → InChart (U u ω) r)
    (he : ∀ᵐ ω ∂P, ∀ u, 0 ≤ u → A u ω = wind (rowPath U r) u ω)
    (ha : ∀ s : ℝ≥0, Measurable[ℱ s] (A s))
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun s => A s ω) (Ici 0))
    {Z : ℝ → Ω → E} {f : Lifted n → E} {g : E → Lifted n}
    (hf : Measurable f) (hg : Measurable g)
    (hz : ∀ᵐ ω ∂P, ∀ s, 0 ≤ s → f (U s ω,A s ω) = Z s ω ∧ g (Z s ω) = (U s ω,A s ω)) :
    ∃ K : ℝ≥0 → Kernel E E, (∀ t, IsMarkovKernel (K t)) ∧ StrongTransition P ℱ Z K := by
  apply projected_transition p q hi he ha hc hf hg
  filter_upwards [hz] with ω hw s hs
  exact ⟨(hw s hs).1,fun t w => by rw [(hw s hs).2]⟩

end FlagAreas.Manuscript
