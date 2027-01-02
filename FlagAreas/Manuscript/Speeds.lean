module

public import FlagAreas.Manuscript.Joint
public import FlagAreas.Speeds.Markov
public import FlagAreas.SkewProduct.Arguments
public import FlagAreas.Manuscript.Endpoint
public import FlagAreas.Area.Slutsky
public import FlagAreas.Clock.StrongLaw
public import FlagAreas.Localizing

/-! Lines 1019–1023 of §5. Independent Brownian motions of arbitrary speeds
are added to the stochastic areas. -/

open Filter Topology MeasureTheory Set ProbabilityTheory FlagAreas.Geometry FlagAreas.Area
open FlagAreas.SkewProduct FlagAreas.Speeds
open scoped NNReal Matrix.Norms.Operator ComplexConjugate FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Manuscript

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {r : Fin (n+1)}
    {X : ℝ → Ω → FullFlag (n+1)} {A : ℝ → Ω → State (n+1)}
    {β : Fin (n+1) → ℝ≥0 → Ω → ℝ}

/-- The angles θⱼ(t) + cⱼ βⱼ(t). -/
def perturbed (c : Coord (n+1)) (A : ℝ → Ω → State (n+1)) (β : Fin (n+1) → ℝ≥0 → Ω → ℝ)
    (t : ℝ) (ω : Ω) : State (n+1) :=
  A t ω + WithLp.toLp 2 (fun i => c i * β i t.toNNReal ω)

/-- Lines 1019–1023. The process with squared moduli λⱼ and arguments
θⱼ + cⱼ βⱼ is a diffusion on the sphere for any real speeds. It solves the
martingale problem and is strong Markov. Its generator differs from the one
at speed √2 by half the sum of (cⱼ² − 2) ∂²/∂θⱼ².
The pair of masses and angles solves the martingale problem with the added
coefficients cⱼ²/2, for every C² test on the positive orthant.

The Brownian motions are independent of the flag path. They need not be
adapted to the original filtration, so a new filtration is used. -/
theorem WithArea.unequal_speeds (h : WithArea P ℱ r X A) (hn : 0 < n) (c : Coord (n+1))
    (hβ : ∀ i, IsBrownianReal (β i) P) (hm : ∀ i t, Measurable (β i t))
    (hind : iIndepFun (fun i => realPath (β i)) P)
    (hx : IndepFun (Affine.flags X) (inputPaths β) P) :
    ∃ (𝒢 : Filtration ℝ≥0 m) (V : ℝ → Ω → Row (n+1)),
      Speeds.Diffusion c P 𝒢 V ∧
      (∃ K : ℝ≥0 → Kernel (Row (n+1)) (Row (n+1)),
        (∀ t, IsMarkovKernel (K t)) ∧ StrongTransition P 𝒢 V K) ∧
      (∀ᵐ ω ∂P, ∀ t, 0 ≤ t → ∀ j, V t ω j = ↑(Real.sqrt ((X t ω).weights r j)) *
        Complex.exp (↑(perturbed c A β t ω j) * Complex.I)) ∧
      ∀ f : Coord (n+1) → Coord (n+1) → ℂ,
        (∀ z ∈ Gaussian.orthant (n+1), ContDiffAt ℝ 2 (Function.uncurry f) z) →
        GeneratorTest P 𝒢 (fun t ω => f (flagWeights X r t ω) (perturbed c A β t ω))
          (fun t ω => angularGenerator (torusCov c) f (flagWeights X r t ω)
            (perturbed c A β t ω)) := by
  classical
  have p := h.diffusion
  have hi := h.initial
  obtain ⟨a,g⟩ := Immersion.reconstruct (by omega : 2 ≤ n+1) p hi
  let L := Immersion.recovered a r X
  have hL : IndepFun (Uniqueness.tracePath L) (inputPaths β) P := by
    let Ψ (w : ℝ≥0 → FullFlag (n+1)) : Uniqueness.Trace (n+1) :=
      fun t => Symmetry.entries (Immersion.lift a r t w)
    have hΨ : Measurable Ψ := Measurable.of_eval fun t =>
      (Normal.entry_embedding (n+1)).measurable.comp ((Immersion.lift_past a r).1 t)
    exact hx.comp hΨ measurable_id
  obtain ⟨𝒢,q,hq⟩ := spun_problem g.cont g.problem hβ hm hind hL c
  let U := spun c β L
  have hb : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => β i t ω) ∧ β i 0 ω = 0 :=
    ae_all_iff.mpr fun i => (hβ i).cont.and (hβ i).eval_zero_ae_eq_zero
  have norm (t : ℝ) (ω : Ω) (j : Fin (n+1)) : ‖U t ω r j‖ = ‖L t ω r j‖ := by
    change ‖spun c β L t ω r j‖ = _
    rw [spun_entry,norm_mul,Berger.wave_norm,mul_one]
  have inside : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → InChart (U t ω) r := by
    filter_upwards [g.projection] with ω hω t ht j
    exact norm_ne_zero_iff.mp (by rw [norm]; exact norm_ne_zero_iff.mpr ((hω t ht).1 j))
  have start : ∀ᵐ ω ∂P, Immersion.Positive r (U 0 ω) := by
    filter_upwards [g.initial,hb] with ω hω h0
    have e (j : Fin (n+1)) : U 0 ω r j = L 0 ω r j := by
      change spun c β L 0 ω r j = _
      rw [spun_entry,Real.toNNReal_zero,(h0 j).2]
      simp [Berger.wave]
    exact ⟨fun j => by rw [e]; exact hω.1 j,fun j => by rw [e]; exact hω.2 j⟩
  have mass : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → weights (U t ω) r = flagWeights X r t ω := by
    filter_upwards [g.projection] with ω hω t ht
    rw [flagWeights,← (hω t ht).2.1,projection,flag_weights]
    funext j
    change ‖U t ω r j‖^2 = ‖L t ω r j‖^2
    rw [norm]
  have angle : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → wind (rowPath U r) t ω = perturbed c A β t ω := by
    filter_upwards [g.identify p (p.random_affine hi) (h.ito hn) h.continuous,
      g.projection,g.cont.paths,hb] with ω ha hp hc hb' t ht
    ext j
    have H : ContinuousOn (fun s => rowPath L r s ω) (Ici 0) :=
      ((row_smooth r).continuous.comp continuous_subtypeVal).comp_continuousOn hc
    have E := Berger.wind_rotate (Z := rowPath L r) (B := β j) (x := ω) (y := ω) H
      (fun s hs => (hp s hs).1) (hb' j).1 (hb' j).2 (c j) ⟨t,ht⟩ j
    have e : wind (rowPath U r) t ω j = wind (Berger.rotate (rowPath L r) (β j) (c j)) t (ω,ω) j := by
      simp only [wind,WithLp.ofLp_toLp]
      congr 1
      funext s
      change spun c β L s ω r j = _
      rw [spun_entry,mul_comm]
      rfl
    have et : (⟨t,ht⟩ : ℝ≥0) = t.toNNReal := (Real.toNNReal_of_nonneg ht).symm
    rw [e]
    refine E.trans ?_
    change wind (rowPath L r) t ω j + β j ⟨t,ht⟩ ω * c j = A t ω j + c j * β j t.toNNReal ω
    rw [ha t ht,et,mul_comm (c j)]
  have M := positive_model q hq (fun V => speed_data c V r) inside start
  refine ⟨𝒢,rowPath U r,row_diffusion q hq r,row_transition (speed_skew c) q hq r,?_,
    fun f hf => ?_⟩
  · filter_upwards [positive_phase q inside start,mass,angle] with ω e hw ha t ht j
    have hs : Real.sqrt ((X t ω).weights r j) = ‖U t ω r j‖ := by
      rw [show (X t ω).weights r j = ‖U t ω r j‖^2 from (congrFun (hw t ht) j).symm]
      exact Real.sqrt_sq (norm_nonneg _)
    rw [hs,← ha t ht]
    exact (e t ht j).symm
  have d := (angular_increments M f hf).congr
    (F' := Patching.increment (fun t ω => f (flagWeights X r t ω) (perturbed c A β t ω)))
    (G' := fun t ω => angularGenerator (torusCov c) f (flagWeights X r t ω)
      (perturbed c A β t ω)) (by
      filter_upwards [mass,angle] with ω hw ha t ht
      simp only [Patching.increment]
      rw [hw t ht,ha t ht,hw 0 le_rfl,ha 0 le_rfl]
      exact ⟨rfl,rfl⟩)
  let G := (Gaussian.orthant (n+1)).piecewise (Function.uncurry f) (fun _ => 0)
  have hc : ContinuousOn (Function.uncurry f) (Gaussian.orthant (n+1)) :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hG : Measurable G := hc.measurable_piecewise continuous_const.continuousOn
    (Gaussian.orthant_open _).measurableSet
  have hY : Measurable[𝒢 0] (fun ω => weights (U 0 ω) r) := by
    have H := q.entry 0 r
    let _ := 𝒢 0
    exact Measurable.of_eval fun j => (H j).norm.pow_const 2
  refine ⟨d,Patching.test_iff d
    (hG.comp (hY.prodMk (measurable_const (a := (0 : Coord (n+1)))))) ?_⟩
  filter_upwards [mass,angle,inside] with ω hw ha hc'
  have hz : (weights (U 0 ω) r,(0 : Coord (n+1))) ∈ Gaussian.orthant (n+1) :=
    fun j => weight_pos _ _ (hc' 0 le_rfl) j
  change f (flagWeights X r 0 ω) (perturbed c A β 0 ω) = G (weights (U 0 ω) r,0)
  rw [show G (weights (U 0 ω) r,0) = f (weights (U 0 ω) r) 0 from piecewise_eq_of_mem _ _ _ hz,
    ← hw 0 le_rfl,← ha 0 le_rfl,wind_zero]
  rfl

/-- From fixed initial masses, the perturbed angles solve the martingale
problem assumed in angular_limit, with B = diag(cⱼ²/2). -/
theorem WithArea.unequal_problem (h : WithArea P ℱ r X A) (hn : 0 < n) (c : Coord (n+1))
    (hβ : ∀ i, IsBrownianReal (β i) P) (hm : ∀ i t, Measurable (β i t))
    (hind : iIndepFun (fun i => realPath (β i)) P)
    (hx : IndepFun (Affine.flags X) (inputPaths β) P)
    {x : Coord (n+1)} (hi : ∀ᵐ ω ∂P, (X 0 ω).weights r = x) :
    ∃ 𝒢 : Filtration ℝ≥0 m,
      AngularProblem (torusCov c) P 𝒢 (flagWeights X r) (perturbed c A β) := by
  obtain ⟨𝒢,_,_,_,_,g⟩ := h.unequal_speeds hn c hβ hm hind hx
  refine ⟨𝒢,fun f hf => (g f hf).2.mpr ?_⟩
  have h0 : ∀ᵐ ω ∂P, ∀ i, β i 0 ω = 0 := ae_all_iff.mpr fun i => (hβ i).eval_zero_ae_eq_zero
  refine (integrable_const (f x 0)).congr ?_
  filter_upwards [hi,h0,Joint.initial_area (by omega) h.diffusion h.initial (h.ito hn)
    h.continuous] with ω hω hb ha
  have e : perturbed c A β 0 ω = 0 := by
    unfold perturbed
    rw [ha,Real.toNNReal_zero]
    simp only [hb,mul_zero]
    ext i
    simp
  rw [flagWeights,hω,e]
  rfl

/-- Lines 1019–1023. The joint Cauchy limit holds for arbitrary real speeds.
Independence of the Brownian motions is not needed for this part. -/
theorem WithArea.unequal_limit (h : WithArea P ℱ r X A) (hn : 0 < n) (c : Coord (n+1))
    (hβ : ∀ i, IsBrownianReal (β i) P) (hm : ∀ i t, Measurable (β i t)) :
    Tendsto (fun t : ℝ => P.toProbabilityMeasure.map (fun ω => t⁻¹ • perturbed c A β t ω))
      atTop (𝓝 (limitLaw (n+1))) ∧ IndependentCauchy (limitLaw (n+1)) := by
  refine ⟨?_,cauchy n⟩
  let Z (t : ℝ) (ω : Ω) : State (n+1) := t⁻¹ • A t.toNNReal ω
  apply Area.transfer_limit P.toProbabilityMeasure (X := Z)
  · exact fun t => (h.meas t.toNNReal).const_smul t⁻¹
  · intro t ht
    have H : Measurable (A t) := by simpa [Real.coe_toNNReal _ ht] using h.meas t.toNNReal
    have G : Measurable (fun ω => (WithLp.toLp 2 fun i => c i * β i t.toNNReal ω : State (n+1))) :=
      (PiLp.continuous_toLp 2 _).measurable.comp
        (Measurable.of_eval fun i => measurable_const.mul (hm i _))
    exact ((H.add G).const_smul t⁻¹).aemeasurable
  · refine (area_limit hn h.diffusion h.initial h.integral).1.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp only [Z,Real.coe_toNNReal _ ht]
  intro j
  let D (t : ℝ) (ω : Ω) := c j * (β j t.toNNReal ω / t)
  have hd : TendstoInMeasure P D atTop (fun _ => 0) := by
    intro ε hε
    apply tendsto_iff_seq_tendsto.mpr
    intro a ha
    have i : TendstoInMeasure P (D ∘ a) atTop (fun _ => 0) := by
      apply tendstoInMeasure_of_tendsto_ae
      · exact fun _ => (measurable_const.mul ((hm j _).div_const _)).aestronglyMeasurable
      filter_upwards [Clock.strong_law (hβ j) (hm j)] with ω hw
      simpa only [D,Function.comp_apply,mul_zero] using! (hw.comp ha).const_mul (c j)
    exact i ε hε
  intro ε hε
  refine (hd ε hε).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have E (ω : Ω) : D t ω = (t⁻¹ • perturbed c A β t ω) j - Z t ω j := by
    simp only [D,Z,perturbed,Real.coe_toNNReal _ ht,PiLp.smul_apply,PiLp.add_apply,
      smul_eq_mul]
    ring
  simp only [E]
  rfl

/-- The mass and area tests of §4.2 are local martingales with localizing
stopping times, for every C² function on the positive orthant. -/
theorem WithArea.polar_local (h : WithArea P ℱ r X A) (hn : 0 < n)
    (f : Coord (n+1) → Coord (n+1) → ℂ)
    (hf : ∀ z ∈ Gaussian.orthant (n+1), ContDiffAt ℝ 2 (Function.uncurry f) z) :
    LocalMartingale P ℱ
      (Patching.increment (fun t ω => f (flagWeights X r t ω) (A t ω)))
      (fun t ω => jointGenerator f (flagWeights X r t ω) (A t ω)) := by
  have path : ∀ᵐ ω ∂P, ContinuousOn (fun t => (flagWeights X r t ω,(A t ω : Coord (n+1))))
      (Ici 0) ∧ ∀ t, 0 ≤ t → (flagWeights X r t ω,(A t ω : Coord (n+1))) ∈
        Gaussian.orthant (n+1) := by
    filter_upwards [h.diffusion.paths,h.continuous,h.diffusion.random_nonexit h.initial]
      with ω hx ha hi
    refine ⟨((Normal.pivot_cont r).comp_continuousOn hx).prodMk (continuousOn_pi.mpr fun j =>
      (PiLp.continuous_apply 2 (fun _ : Fin (n+1) => ℝ) j).comp_continuousOn ha),
      fun t ht j => hi t ht j⟩
  have cont {g : Coord (n+1) × Coord (n+1) → ℂ}
      (hg : ∀ z ∈ Gaussian.orthant (n+1), ContinuousAt g z) :
      ∀ᵐ ω ∂P, ContinuousOn (fun t => g (flagWeights X r t ω,A t ω)) (Ici 0) :=
    path.mono fun ω hω => (show ContinuousOn g (Gaussian.orthant (n+1)) from
      fun z hz => (hg z hz).continuousWithinAt).comp hω.1 hω.2
  exact ((h.radial_area hn).1 f hf).1.localizing_of_paths
    ((cont fun z hz => (hf z hz).continuousAt).mono fun _ hω => hω.sub continuousOn_const)
    (cont fun z hz => joint_continuous (hf z hz) hz)

end FlagAreas.Manuscript
