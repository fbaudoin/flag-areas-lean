module

public import FlagAreas.Patching.Centered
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
theorem ChartModel.read {B : Cov n} (p : ChartModel P ℱ U r B a)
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

def IncrementProblem (P : Measure Ω) (ℱ : Filtration ℝ≥0 m)
    (Y : ℝ → Ω → Coord n) (A : ℝ → Ω → State n) : Prop :=
  ∀ f : Coord n → Coord n → ℂ,
    (∀ p : Coord n × Coord n, (∀ j, 0 < p.1 j) → ContDiffAt ℝ 2 (Function.uncurry f) p) →
    LocalTest P ℱ (increment (fun t ω => f (Y t ω) (A t ω)))
      (fun t ω => jointGenerator f (Y t ω) (A t ω))

theorem ChartModel.increment_problem (p : ChartModel P ℱ U r 0 a) :
    IncrementProblem P ℱ (massPath (rowPath U r)) (wind (rowPath U r)) := by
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
  apply (increment_test (p.cont.observed r a) L p.paths hF hG
    (eF.mono fun _ h => h.1) (eG.mono fun _ h => h.1)).congr
  filter_upwards [eF,eG] with x hx hy t ht
  exact ⟨congrArg₂ (· - ·) (hx.2 t ht) (hx.2 0 le_rfl),hy.2 t ht⟩

theorem ChartModel.joint (p : ChartModel P ℱ U r 0 a)
    {z : Coord n} (hi : ∀ᵐ x ∂P, weights (U 0 x) r = z) :
    JointProblem P ℱ (massPath (rowPath U r)) (wind (rowPath U r)) := by
  intro f hf
  apply restore_const (p.increment_problem f hf) (z := f z 0)
  filter_upwards [hi] with x hx
  change f (weights _ r) _ = _
  rw [hx,wind_zero]
  rfl

open Area

theorem joint_increments (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r)
    (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ x ∂P, ContinuousOn (fun t => A t x) (Ici 0))
    : IncrementProblem P ℱ (flagWeights X r) A := by
  obtain ⟨b,h⟩ := Immersion.reconstruct hn p hi
  have he := h.identify p (p.random_affine hi) s c
  have hw : ∀ᵐ x ∂P, ∀ t, 0 ≤ t →
      weights (Immersion.recovered b r X t x) r = flagWeights X r t x := by
    filter_upwards [h.projection] with x hx t ht
    rw [flagWeights,← (hx t ht).2.1,projection,flag_weights]
  intro f hf
  apply (h.model.increment_problem f hf).congr
  filter_upwards [hw,he] with x hx ha t ht
  simp only [Patching.increment,massPath]
  change f (weights _ r) _ - f (weights _ r) _ = _ ∧ jointGenerator f (weights _ r) _ = _
  rw [hx t ht,ha t ht,hx 0 le_rfl,ha 0 le_rfl]
  exact ⟨rfl,rfl⟩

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
  intro f hf
  apply restore_const (joint_increments hn p hi s c f hf) (z := f z 0)
  obtain ⟨b,h⟩ := Immersion.reconstruct hn p hi
  filter_upwards [hz,h.identify p (p.random_affine hi) s c] with x hx ha
  rw [flagWeights,hx,ha 0 le_rfl,wind_zero]
  rfl

end FlagAreas.Gaussian
