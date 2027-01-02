module

public import FlagAreas.Transport.Convergence
public import FlagAreas.Strong.Realize

/-! A nonanticipating lift using discrete transport followed by dyadic extension. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Transport

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t T : ℝ} {M : Mesh T} [IsProbabilityMeasure P]

open PathArea Construction.Dyadic

variable [NeZero n] {a : ℝ → ℕ → ℕ}


def raw (a : ℝ → ℕ → ℕ) (t : ℝ) (w : Paths n) :=
  limUnder atTop (fun k => predict (choose (w 0)) w (Mesh.uniform t) (a t k))

def lift (a : ℝ → ℕ → ℕ) (t : ℝ) (w : Paths n) :=
  version (fun s => raw a s w) (max t 0)

def run (a : ℝ → ℕ → ℕ) (X : ℝ → Ω → FullFlag n) (t : ℝ) :=
  lift a t ∘ Affine.flags X

theorem raw_meas (a : ℝ → ℕ → ℕ) (t : ℝ) : Measurable (raw (n := n) a t) := by
  have hc : CompactSpace (Frame n) := inferInstance
  have K (E : Type) [MetricSpace E] [CompactSpace E] : PolishSpace E := inferInstance
  have := @K (Frame n) inferInstance hc
  have : TopologicalSpace.IsCompletelyMetrizableSpace (Frame n) := this.toIsCompletelyMetrizableSpace
  have H := ((choose_meas n).comp (measurable_pi_apply (0:ℝ≥0))).prodMk
    (measurable_id (α := Paths n))
  exact (StronglyMeasurable.limUnder (l := atTop) fun k =>
    ((predict_meas (Mesh.uniform t) (a t k)).comp H).stronglyMeasurable).measurable

theorem lift_meas (a : ℝ → ℕ → ℕ) (t : ℝ) : Measurable (lift (n := n) a t) :=
  @PathArea.measurable_version (Frame n) _ (Strong.frameComplete n) _ _ _
    (Normal.frameMeasurable n) (Normal.frameBorel n) (Normal.frameCountable n)
    (raw a) (fun s _ => raw_meas a s) _ (le_max_right t 0)

theorem lift_past (a : ℝ → ℕ → ℕ) : Immersion.Past (lift (n := n) a) := by
  refine ⟨fun t => lift_meas a t,?_⟩
  intro t v w he
  unfold lift version
  rw [max_eq_left t.coe_nonneg]
  apply congrArg (limUnder atTop : (ℕ → Frame n) → Frame n)
  funext k
  unfold raw
  apply congrArg (limUnder atTop : (ℕ → Frame n) → Frame n)
  funext N
  rw [he 0 bot_le]
  refine past (choose (w 0)) (sample_bounds k t.coe_nonneg).1.1 _ _ ?_
  intro s hs
  exact he s (hs.trans (by
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ (sample_bounds k t.coe_nonneg).1.1]
    exact (sample_bounds k t.coe_nonneg).1.2))

theorem select (p : ContinuousFrame P ℱ U) (h : MatrixProblem horizontalDir P ℱ U)
    (hi : ∀ᵐ ω ∂P, choose (flag (U 0 ω)) = U 0 ω) :
    ∃ a : ℝ → ℕ → ℕ, ∀ᵐ ω ∂P,
      Regular (fun t => raw a t (Affine.flags (projection U) ω)) ∧
      ∀ t, 0 ≤ t → run a (projection U) t ω = U t ω := by
  have H (t : ℝ) : ∃ b : ℕ → ℕ, ∀ᵐ ω ∂P, 0 ≤ t →
      Tendsto (fun k => predict (U 0 ω) (Affine.flags (projection U) ω)
        (Mesh.uniform t) (b k)) atTop (𝓝 (U t ω)) := by
    by_cases ht : 0 ≤ t
    · obtain ⟨b,_,hb⟩ := (limit p h ht (Mesh.uniform t)).exists_seq_tendsto_ae
      exact ⟨b,hb.mono fun _ hw _ => hw⟩
    exact ⟨id,.of_forall fun _ h => (ht h).elim⟩
  choose a ha using H
  refine ⟨a,?_⟩
  filter_upwards [p.paths,hi,ae_all_iff.mpr fun k => ae_all_iff.mpr
    (fun j => ha (point k j))] with ω hp he hw
  have K (k j : ℕ) : raw a (point k j) (Affine.flags (projection U) ω) = U (point k j) ω := by
    have E : choose (Affine.flags (projection U) ω 0) = U 0 ω := he
    unfold raw
    rw [E]
    exact (hw k j (by unfold point; positivity)).limUnder_eq
  refine ⟨regular_of_continuous hp K,fun t ht => ?_⟩
  simp only [run,Function.comp_apply,lift,max_eq_left ht]
  exact version_eq hp K ht

end FlagAreas.Transport
