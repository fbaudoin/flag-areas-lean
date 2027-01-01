module

public import FlagAreas.Joint.Extension
public import FlagAreas.Joint.Bounds

/-! Compactly supported joint tests of the chart and the horizontal winding. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Joint

variable {n : ℕ}


open Patching

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {A : ℝ → Ω → State n} {F : Space n → ℂ}

def state (r : Fin n) (X : ℝ → Ω → FullFlag n) (A : ℝ → Ω → State n) (t : ℝ) (x : Ω) : Space n :=
  (coordinates X r t x, (A t x : Coord n))

def Problem (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (r : Fin n)
    (X : ℝ → Ω → FullFlag n) (A : ℝ → Ω → State n) : Prop :=
  ∀ F : Space n → ℂ, ContDiff ℝ 2 F → HasCompactSupport F →
    LocalTest P ℱ (fun t x => F (state r X A t x))
      (fun t x => Function.uncurry (generator r F) (state r X A t x))

theorem state_observed (p : FlagDiffusion P ℱ r X) (ha : ∀ t : ℝ≥0, Measurable[ℱ t] (A t))
    (hf : Continuous F) : Observed ℱ (fun t x => F (state r X A t x)) := by
  intro t ht
  have H := ha t.toNNReal
  have K := p.adapted t.toNNReal
  rw [Real.coe_toNNReal _ ht] at H K
  let _ := ℱ t.toNNReal
  exact hf.measurable.comp (K.prodMk (Measurable.of_eval fun j =>
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).measurable.comp H))

theorem compact_bound (hf : Continuous F) (hs : HasCompactSupport F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖F x‖ ≤ C := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun x => ?_⟩
  by_cases h : x ∈ tsupport F
  · exact (hC x h).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport h,norm_zero]
    exact le_max_right _ _

theorem bounded (p : FlagDiffusion P ℱ r X) (ha : ∀ t : ℝ≥0, Measurable[ℱ t] (A t))
    (hc : ∀ᵐ x ∂P, ContinuousOn (fun s => A s x) (Ici 0))
    (hf : ContDiff ℝ 2 F) (hs : HasCompactSupport F) :
    BoundedTest P (fun t x => F (state r X A t x))
      (fun t x => Function.uncurry (generator r F) (state r X A t x)) := by
  have hg := generator_cont r hf
  refine ⟨fun t ht => ((state_observed p ha hf.continuous t ht).mono (ℱ.le _) le_rfl).aestronglyMeasurable,
    fun t ht => ((state_observed p ha hg t ht).mono (ℱ.le _) le_rfl).aestronglyMeasurable,?_,?_⟩
  · filter_upwards [p.paths,hc] with x hx h'
    exact hg.comp_continuousOn (hx.prodMk (continuousOn_pi.mpr fun j =>
      (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp_continuousOn h'))
  · obtain ⟨C,hC,e⟩ := compact_bound hf.continuous hs
    obtain ⟨D,_,g⟩ := compact_bound hg (generator_support r hs)
    exact ⟨max C D,hC.trans (le_max_left _ _),Eventually.of_forall fun _ _ _ =>
      ⟨(e _).trans (le_max_left _ _),(g _).trans (le_max_right _ _)⟩⟩

theorem local_test (p : ContinuousFrame P ℱ U) (problem : MatrixProblem horizontalDir P ℱ U)
    (a : Coord n) (hf : ContDiff ℝ 2 F)
    (he : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → rowExp (logState a (rowPath U r) t x) = U t x r)
    (L : Row n) :
    ChartTest P ℱ (logState a (rowPath U r))
      (fun t x => F (state r (projection U) (wind (rowPath U r)) t x))
      (fun t x => Function.uncurry (generator r F)
        (state r (projection U) (wind (rowPath U r)) t x)) L := by
  obtain ⟨G,hG,e⟩ := extension r a L hf
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp e.eventually_nhds
  refine ⟨δ,_,_,hd,problem G hG,p.bounded _ hG,?_,?_⟩
  · exact p.paths.mono fun _ hx =>
      (hG.continuous.comp continuous_subtypeVal).comp_continuousOn hx
  filter_upwards [he] with x hx t ht hdist
  have H := hδ hdist
  have h₁ := H.self_of_nhds _ (hx t ht)
  have h₂ := local_generator r a hf H (U t x) (hx t ht)
  simp only [logState_angles] at h₁ h₂
  simp only [state,projected_coordinates,Function.uncurry]
  exact ⟨h₁.symm,h₂.symm⟩

theorem horizontal_problem [IsProbabilityMeasure P] (hn : 2 ≤ n) (hv : InChart V r)
    (p : ContinuousFrame P ℱ U) (init : ∀ᵐ x ∂P, U 0 x = V)
    (hp : MatrixProblem horizontalDir P ℱ U) :
    Problem P ℱ r (projection U) (wind (rowPath U r)) := by
  intro F hf hs
  have H := hp.log_paths (fun X => horizontal_data X r) hn hv p init
  have q := horizontal_projection hn hv p init hp
  have h := p.lift (hp.nonexit (fun X => horizontal_data X r) hn hv p.paths init)
  have ha (t : ℝ≥0) : Measurable[ℱ t] (wind (rowPath U r) t) :=
    wind_adapted (fun t j => p.entry t r j) t
  exact chart_test (bounded q ha (h.paths.mono fun _ hx => hx.2) hf hs)
    (p.observed r (initialAngles V r)) univ
    (fun L _ => local_test p hp _ hf (H.mono fun _ hx => hx.2) L)
    (H.mono fun _ hx => ⟨hx.1,fun _ _ => mem_univ _⟩)
    (state_observed q ha hf.continuous) (state_observed q ha (generator_cont r hf))

open Construction SkewProduct

/-- The positive-section lift and the joint martingale problem for the same
area process, starting at an arbitrary interior flag. -/
theorem flag_area (hn : 2 ≤ n) (W : FullFlag n) (hw : ∀ j, 0 < W.weights r j) :
    ∃ (P : SkewProduct.Law n) (ℱ : Hist n) (X : FlagPath n) (A : Angles n)
      (Y : ℝ → Sample n → Frame n),
      WithArea P ℱ r W X A ∧ Problem P ℱ r X A ∧ ContinuousFrame P ℱ Y ∧
      MatrixProblem horizontalDir P ℱ Y ∧ X = projection Y ∧ A = wind (rowPath Y r) ∧
      ∀ᵐ ω ∂(P : Measure _), ∀ t, 0 ≤ t → InChart (Y t ω) r ∧
        liftMatrix ((X t ω).chart r) (A t ω) = Y t ω := by
  obtain ⟨P,ℱ,_,_,U,h,p,hp,rfl,rfl,e⟩ := horizontal_lift hn W hw
  refine ⟨P,ℱ,_,_,U,h,?_,p,hp,rfl,rfl,e⟩
  have H : ∀ᵐ ω ∂(P : Measure _), InChart (U 0 ω) r ∧
      liftMatrix (W.chart r) 0 = U 0 ω := by
    filter_upwards [h.initial,e] with ω hω he
    simpa only [hω,wind_zero] using he 0 le_rfl
  obtain ⟨x,hx⟩ := H.exists
  exact horizontal_problem hn hx.1 p
    (H.mono fun _ hy => Subtype.ext (hy.2.symm.trans hx.2)) hp

end FlagAreas.Joint
