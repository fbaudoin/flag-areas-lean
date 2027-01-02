module

public import FlagAreas.Joint.Reduced

/-! Generator identities with random initial data. Subtracting the initial
test value gives a local martingale without a moment assumption. For the
uncentered test, integrability of its initial value is necessary and sufficient. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {F G : ℝ → Ω → ℂ}

omit [IsProbabilityMeasure P] in
theorem LocalTest.initial_integrable (h : LocalTest P ℱ F G) :
    Integrable (F 0) P := by
  obtain ⟨τ,_,M,hM,e⟩ := h
  apply ((hM 0).integrable 0).congr
  filter_upwards [e] with x hx
  simp [hx 0 0,compensated,accumulated]

theorem Patching.test_iff (h : LocalTest P ℱ (Patching.increment F) G)
    {Z : Ω → ℂ} (hm : Measurable[ℱ 0] Z) (he : F 0 =ᵐ[P] Z) :
    LocalTest P ℱ F G ↔ Integrable (F 0) P :=
  ⟨LocalTest.initial_integrable,fun hi => restore h hm (hi.congr he) he⟩

open FlagAreas.Affine

variable {n : ℕ} {r : Fin (n+1)} {X : ℝ → Ω → FullFlag (n+1)} {A : ℝ → Ω → State (n+1)}

theorem Joint.random_test (hn : 0 < n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r)
    (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ ω ∂P, ContinuousOn (fun t => A t ω) (Ici 0))
    (ha : ∀ t : ℝ≥0, Measurable[ℱ t] (A t))
    (f : SmallSpace n → ℂ) (hf : ContDiff ℝ 2 f) :
    let H := fun t ω => f (small r (X t ω),A t ω)
    let L := fun t ω => smallGenerator f (small r (X t ω)) (A t ω)
    LocalTest P ℱ (Patching.increment H) L ∧ (LocalTest P ℱ H L ↔ Integrable (H 0) P) := by
  intro H L
  have g := hf.comp (reduce r).contDiff
  have d : LocalTest P ℱ (Patching.increment H) L := by
    apply (cylindrical_increment (by omega) p hi s c ha _ g).congr
    filter_upwards [p.random_nonexit hi] with ω e t ht
    exact ⟨rfl,small_eq r hf (pivot_one (e t ht)) (A t ω)⟩
  have hm := state_observed (p.random_affine hi) ha g.continuous 0 le_rfl
  rw [Real.toNNReal_zero] at hm
  exact ⟨d,Patching.test_iff d hm .rfl⟩

theorem Affine.random_test (hn : 0 < n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r)
    (f : Chart n → ℂ) (hf : ContDiff ℝ 2 f) :
    let H := fun t ω => f (small r (X t ω))
    let L := fun t ω => laplacian f (small r (X t ω)) / 2
    LocalTest P ℱ (Patching.increment H) L ∧ (LocalTest P ℱ H L ↔ Integrable (H 0) P) := by
  intro H L
  obtain ⟨A,_,_,_,_,_,ha,hc,hs,_⟩ := Immersion.realize (by omega) P.toProbabilityMeasure p hi
  have g := hf.comp (omitRow r).contDiff
  have d : LocalTest P ℱ (Patching.increment H) L := by
    apply (Joint.cylindrical_increment (by omega) p hi hs.left (hc.mono fun _ h => h.continuousOn)
      ha _ (g.comp contDiff_fst)).congr
    filter_upwards [p.random_nonexit hi] with ω e t ht
    refine ⟨rfl,?_⟩
    exact (Joint.first r _ g (X t ω) (e t ht) (A t ω)).trans (by
      unfold L small
      rw [← laplacian_eq (pivot_one (e t ht)) hf.contDiffAt,mul_div_cancel_left₀ _ two_ne_zero])
  have hm : Measurable[ℱ 0] (H 0) :=
    g.continuous.measurable.comp ((Normal.coords_meas r).comp (p.adapted 0))
  exact ⟨d,Patching.test_iff d hm .rfl⟩

theorem Gaussian.random_test (hn : 0 < n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r)
    (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ ω ∂P, ContinuousOn (fun t => A t ω) (Ici 0))
    (f : Coord (n+1) → Coord (n+1) → ℂ)
    (hf : ∀ z, z ∈ orthant (n+1) → ContDiffAt ℝ 2 (Function.uncurry f) z) :
    let Y := flagWeights X r
    let H := fun t ω => f (Y t ω) (A t ω)
    let L := fun t ω => jointGenerator f (Y t ω) (A t ω)
    LocalTest P ℱ (Patching.increment H) L ∧ (LocalTest P ℱ H L ↔ Integrable (H 0) P) := by
  classical
  intro Y H L
  have d := joint_increments (by omega) p hi s c f hf
  let g := (orthant (n+1)).piecewise (Function.uncurry f) (fun _ => 0)
  have hc : ContinuousOn (Function.uncurry f) (orthant (n+1)) :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hg : Measurable g := hc.measurable_piecewise continuous_const.continuousOn
    (orthant_open _).measurableSet
  have hm : Measurable[ℱ 0] (Y 0) := by
    have hX := p.adapted 0
    let _ := ℱ 0
    exact Measurable.of_eval fun j => (Normal.weight_cont r j).measurable.comp hX
  refine ⟨d,Patching.test_iff d (hg.comp (hm.prodMk (measurable_const (a := (0 : Coord (n+1)))))) ?_⟩
  filter_upwards [hi,Joint.initial_area (by omega) p hi s c] with ω hw ha
  change f (Y 0 ω) (A 0 ω) = g (Y 0 ω,0)
  rw [ha,show g (Y 0 ω,0) = f (Y 0 ω) 0 from piecewise_eq_of_mem _ _ _ hw]
  rfl

theorem Polar.random_test (hn : 0 < n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r)
    (f : Coord (n+1) → ℂ) (hf : ∀ y, (∀ j, 0 < y j) → ContDiffAt ℝ 2 f y) :
    let Y := flagWeights X r
    let H := fun t ω => f (Y t ω)
    let L := fun t ω => massGenerator f (Y t ω)
    LocalTest P ℱ (Patching.increment H) L ∧ (LocalTest P ℱ H L ↔ Integrable (H 0) P) := by
  intro Y H L
  obtain ⟨A,_,_,_,_,_,_,hc,hs,_⟩ := Immersion.realize (by omega) P.toProbabilityMeasure p hi
  obtain ⟨d,e⟩ := Gaussian.random_test hn p hi hs.left (hc.mono fun _ h => h.continuousOn)
    (fun y _ => f y) (fun z hz => (hf z.1 hz).comp z contDiffAt_fst)
  have eq : (fun t ω => jointGenerator (fun y _ => f y) (Y t ω) (A t ω)) = L :=
    funext fun _ => funext fun _ => mass_only _ _ _
  rw [← eq]
  exact ⟨d,e⟩

end FlagAreas
