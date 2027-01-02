module

public import FlagAreas.Joint.Manuscript
public import FlagAreas.Patching.Unbounded

/-! The cylindrical generator on C² functions without a support restriction. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Patching FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Joint

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {A : ℝ → Ω → State n} {W : FullFlag n}

/-- For fixed initial flag no bound on the test or its derivatives is required. -/
theorem cylindrical (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ x ∂P, X 0 x = W) (hw : W ∈ Normal.interior r)
    (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ x ∂P, ContinuousOn (fun t => A t x) (Ici 0))
    (ha : ∀ t : ℝ≥0, Measurable[ℱ t] (A t))
    (F : Space n → ℂ) (hf : ContDiff ℝ 2 F) :
    LocalTest P ℱ (fun t x => F (state r X A t x))
      (fun t x => Function.uncurry (displayed r F) (state r X A t x)) := by
  have e : generator r F = displayed r F := funext fun z => funext (displayed_eq r F z)
  rw [← e]
  have hstart : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r := hi.mono fun _ h => h.symm ▸ hw
  obtain ⟨a,h⟩ := Immersion.reconstruct hn p hstart
  have q := p.random_affine hstart
  have he := h.identify p q s c
  have hc : ∀ᵐ x ∂P, ContinuousOn (fun t => state r X A t x) (Ici 0) := by
    filter_upwards [q.paths,c] with x hx h'
    exact hx.prodMk (continuousOn_pi.mpr fun j =>
      (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp_continuousOn h')
  have hg := generator_cont r hf
  refine unbounded_test (h.cont.observed r 0) ?_ h.model.paths
    (state_observed q ha hf.continuous) (state_observed q ha hg)
    (hc.mono fun _ hx => hf.continuous.comp_continuousOn hx)
    (hc.mono fun _ hx => hg.comp_continuousOn hx)
    (norm_nonneg (F (Affine.coord r W,0))) ?_
  · intro L
    apply Gaussian.local_congr (local_test h.cont h.problem 0 hf (h.log_eq p) L).localChart
    filter_upwards [h.projection,he] with x hp hx t ht
    have H : coordinates (projection (Immersion.recovered a r X)) r t x = coordinates X r t x := by
      unfold coordinates
      rw [(hp t ht).2.1]
    simp only [state,H,hx t ht]
    exact ⟨trivial,trivial⟩
  filter_upwards [hi,he] with x hx h'
  have init : state r X A 0 x = (Affine.coord r W,0) := by
    unfold state coordinates
    rw [hx,h' 0 le_rfl,wind_zero]
    rfl
  exact le_of_eq (congrArg (fun z => ‖F z‖) init)

end FlagAreas.Joint
