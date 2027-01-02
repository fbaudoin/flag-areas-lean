module

public import FlagAreas.Patching.Unbounded
public import FlagAreas.Joint.Continuity
public import FlagAreas.Immersion.Gaussian

/-! Section 4.2, corollary. The generator on all positive-orthant C² tests
and the Gaussian conditional distribution use the same prescribed area. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {r : Fin n} {U : ℝ → Ω → Frame n}
    {X : ℝ → Ω → FullFlag n} {A : ℝ → Ω → State n} {a : Coord n}

def orthant (n : ℕ) := {z : Coord n × Coord n | ∀ j, 0 < z.1 j}

theorem orthant_open (n : ℕ) : IsOpen (orthant n) := by
  simp only [orthant,ofPred_forall]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const ((continuous_apply j).comp continuous_fst)

omit [IsProbabilityMeasure P] in
/-- Use a measurable extension only to define observations off the open domain. -/
theorem ChartModel.read (p : ChartModel P ℱ U r 0 a)
    {f : Coord n × Coord n → ℂ} (hf : ContinuousOn f (orthant n)) :
    ∃ F : ℝ → Ω → ℂ, Observed ℱ F ∧
      ∀ᵐ x ∂P, ContinuousOn (fun t => F t x) (Ici 0) ∧
        ∀ t, 0 ≤ t → F t x = f (weights (U t x) r,wind (rowPath U r) t x) := by
  classical
  let g := (orthant n).piecewise f (fun _ => 0)
  have hg : Measurable g := hf.measurable_piecewise continuous_const.continuousOn
    (orthant_open n).measurableSet
  let Z := rowPath U r
  let L (t : ℝ) (x : Ω) : Coord n × Coord n := (massPath Z t x,wind Z t x)
  refine ⟨fun t => g ∘ L t,?_,?_⟩
  · intro t ht
    apply hg.comp
    have H := wind_adapted (Z := Z) (ℱ := ℱ) (fun t j => p.cont.entry t r j) t.toNNReal
    rw [Real.coe_toNNReal _ ht] at H
    have hmass := masses_obs p.cont r t ht
    let _ := ℱ t.toNNReal
    exact hmass.prodMk (Measurable.of_eval fun j =>
      (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).measurable.comp H)
  filter_upwards [p.interior.paths] with x hx
  have hL : ContinuousOn (fun t => L t x) (Ici 0) :=
    (continuousOn_pi.mpr hx.1).prodMk (continuousOn_pi.mpr fun j =>
      (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp_continuousOn hx.2.1)
  have hm (t : ℝ) (ht : 0 ≤ t) : L t x ∈ orthant n := fun j => (hx.2.2 t ht j).1
  have e (t : ℝ) (ht : 0 ≤ t) : g (L t x) = f (L t x) := piecewise_eq_of_mem _ _ _ (hm t ht)
  exact ⟨(hf.comp hL hm).congr e,e⟩

theorem ChartModel.joint (p : ChartModel P ℱ U r 0 a)
    {z : Coord n} (hi : ∀ᵐ x ∂P, weights (U 0 x) r = z) :
    JointProblem P ℱ (massPath (rowPath U r)) (wind (rowPath U r)) := by
  intro f hf
  obtain ⟨F,hF,eF⟩ := p.read (f := Function.uncurry f)
    (fun z hz => (hf z hz).continuousAt.continuousWithinAt)
  obtain ⟨G,hG,eG⟩ := p.read (f := Function.uncurry (jointGenerator f))
    (fun z hz => (joint_continuous (hf z hz) hz).continuousWithinAt)
  have L (l : Row n) : LocalChart P ℱ (logState a (rowPath U r)) F G l := by
    apply local_congr (p.chart hf l).localChart
    filter_upwards [eF,eG] with x hx hy t ht
    refine ⟨hx.2 t ht,?_⟩
    rw [hy.2 t ht]
    simp [angularGenerator]
  have h0 : ∀ᵐ x ∂P, ‖F 0 x‖ ≤ ‖f z 0‖ := by
    filter_upwards [hi,eF] with x hx h
    rw [h.2 0 le_rfl,hx,wind_zero]
    exact le_rfl
  apply (unbounded_test (p.cont.observed r a) L p.paths hF hG
    (eF.mono fun _ h => h.1) (eG.mono fun _ h => h.1) (norm_nonneg _) h0).congr
  filter_upwards [eF,eG] with x hx hy t ht
  exact ⟨hx.2 t ht,hy.2 t ht⟩

open Area

/-- The corollary of §4.2. The initial masses can be prescribed without
fixing the initial flag. JointProblem quantifies over every C² test on the
positive orthant. The kernel conditions on radial history through T. -/
theorem masses_and_areas (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r)
    {z : Coord n} (hz : ∀ᵐ x ∂P, (X 0 x).weights r = z)
    (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ x ∂P, ContinuousOn (fun t => A t x) (Ici 0))
    (hm : ∀ t : ℝ≥0, Measurable (A t)) :
    JointProblem P ℱ (flagWeights X r) A ∧ Conditional 0 P (flagWeights X r) A := by
  refine ⟨?_,(Immersion.gaussian_area hn p hi s c hm).2.1⟩
  obtain ⟨b,h⟩ := Immersion.reconstruct hn p hi
  have he := h.identify p (p.random_affine hi) s c
  have hw : ∀ᵐ x ∂P, ∀ t, 0 ≤ t →
      weights (Immersion.recovered b r X t x) r = flagWeights X r t x := by
    filter_upwards [h.projection] with x hx t ht
    rw [flagWeights,← (hx t ht).2.1,projection,flag_weights]
  have h0 := (hw.and hz).mono fun x hx => (hx.1 0 le_rfl).trans hx.2
  intro f hf
  apply (h.model.joint h0 f hf).congr
  filter_upwards [hw,he] with x hx ha t ht
  change f (weights _ r) _ = _ ∧ jointGenerator f (weights _ r) _ = _
  rw [hx t ht,ha t ht]
  exact ⟨rfl,rfl⟩

end FlagAreas.Gaussian
