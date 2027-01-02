module

public import FlagAreas.Joint.Manuscript
public import FlagAreas.Patching.Centered

/-! The cylindrical generator on C² functions without a support restriction. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Patching FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Joint

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {A : ℝ → Ω → State n} {W : FullFlag n}

theorem cylindrical_increment (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hstart : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r)
    (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ x ∂P, ContinuousOn (fun t => A t x) (Ici 0))
    (ha : ∀ t : ℝ≥0, Measurable[ℱ t] (A t))
    (F : Space n → ℂ) (hf : ContDiff ℝ 2 F) :
    LocalTest P ℱ (increment (fun t x => F (state r X A t x)))
      (fun t x => Function.uncurry (displayed r F) (state r X A t x)) := by
  have e : generator r F = displayed r F := funext fun z => funext (displayed_eq r F z)
  rw [← e]
  obtain ⟨a,h⟩ := Immersion.reconstruct hn p hstart
  have q := p.random_affine hstart
  have he := h.identify p q s c
  have hc : ∀ᵐ x ∂P, ContinuousOn (fun t => state r X A t x) (Ici 0) := by
    filter_upwards [q.paths,c] with x hx h'
    exact hx.prodMk (continuousOn_pi.mpr fun j =>
      (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp_continuousOn h')
  have hg := generator_cont r hf
  refine increment_test (h.cont.observed r 0) ?_ h.model.paths
    (state_observed q ha hf.continuous) (state_observed q ha hg)
    (hc.mono fun _ hx => hf.continuous.comp_continuousOn hx)
    (hc.mono fun _ hx => hg.comp_continuousOn hx)
  · intro L
    apply Gaussian.local_congr (local_test h.cont h.problem 0 hf (h.log_eq p) L).localChart
    filter_upwards [h.projection,he] with x hp hx t ht
    have H : coordinates (projection (Immersion.recovered a r X)) r t x = coordinates X r t x := by
      unfold coordinates
      rw [(hp t ht).2.1]
    simp only [state,H,hx t ht]
    exact ⟨trivial,trivial⟩

theorem initial_area (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r)
    (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ x ∂P, ContinuousOn (fun t => A t x) (Ici 0)) :
    ∀ᵐ x ∂P, A 0 x = 0 := by
  obtain ⟨_,h⟩ := Immersion.reconstruct hn p hi
  filter_upwards [h.identify p (p.random_affine hi) s c] with x hx
  rw [hx 0 le_rfl,wind_zero]

/-- For fixed initial flag no bound on the test or its derivatives is required. -/
theorem cylindrical (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ x ∂P, X 0 x = W) (hw : W ∈ Normal.interior r)
    (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ x ∂P, ContinuousOn (fun t => A t x) (Ici 0))
    (ha : ∀ t : ℝ≥0, Measurable[ℱ t] (A t))
    (F : Space n → ℂ) (hf : ContDiff ℝ 2 F) :
    LocalTest P ℱ (fun t x => F (state r X A t x))
      (fun t x => Function.uncurry (displayed r F) (state r X A t x)) := by
  have hstart : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r := hi.mono fun _ h => h.symm ▸ hw
  apply restore_const (cylindrical_increment hn p hstart s c ha F hf)
    (z := F (Affine.coord r W,0))
  filter_upwards [hi,initial_area hn p hstart s c] with x hx h'
  unfold state coordinates
  rw [hx,h']
  rfl

end FlagAreas.Joint
