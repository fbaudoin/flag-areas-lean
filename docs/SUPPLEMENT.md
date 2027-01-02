# Supporting statements

Generated from [Appendix.lean](../checks/Appendix.lean). See also the [numbered statements](STATEMENTS.md) and [comparison notes](REMAINING.md).

The common realization combines several sections of the paper. The last two groups cover the prose following the final lemma.

## §4.2 · Signed area, all partitions and uniqueness

[TeX lines 777–792](../paper/EJP2504-019-revised.tex#L777-L792)

[Manuscript.areaStep_complex](../FlagAreas/Manuscript/Area.lean#L25) · [Manuscript.area_iff](../FlagAreas/Manuscript/Area.lean#L73) · [Manuscript.area_exists](../FlagAreas/Manuscript/Area.lean#L107) · [Manuscript.WithArea.partitions](../FlagAreas/Manuscript/Area.lean#L97) · [Manuscript.WithArea.unique](../FlagAreas/Manuscript/Area.lean#L103)

~~~lean
FlagAreas.Manuscript.areaStep_complex {n : ℕ} (j : Fin (n + 1)) (z w : Affine.Chart n) :
  ↑(Manuscript.areaStep j z w) =
    (∑ i, (z (i, j) * (starRingEnd ℂ) (w (i, j) - z (i, j)) - (starRingEnd ℂ) (z (i, j)) * (w (i, j) - z (i, j)))) /
        (2 * Complex.I) /
      ↑(1 + Affine.radius z j)
FlagAreas.Manuscript.area_iff.{u_1} {n : ℕ} {Ω : Type u_1} [m : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
  {ℱ : MeasureTheory.Filtration NNReal m} {r : Fin (n + 1)} {X : ℝ → Ω → Geometry.FullFlag (n + 1)}
  {A : ℝ → Ω → State (n + 1)} [MeasureTheory.IsProbabilityMeasure P] (hn : 0 < n) (p : Normal.Diffusion P ℱ X)
  (hi : ∀ᵐ (ω : Ω) ∂P, X 0 ω ∈ Normal.interior r) (a : ℝ) :
  Manuscript.AreaLimit P r X A a ↔ Area.IsArea P r (Area.flagCoordinates X r) A
FlagAreas.Manuscript.area_exists.{u_1} {n : ℕ} {Ω : Type u_1} [m : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
  {ℱ : MeasureTheory.Filtration NNReal m} {r : Fin (n + 1)} {X : ℝ → Ω → Geometry.FullFlag (n + 1)}
  [MeasureTheory.IsProbabilityMeasure P] (hn : 0 < n) (p : Normal.Diffusion P ℱ X)
  (hi : ∀ᵐ (ω : Ω) ∂P, X 0 ω ∈ Normal.interior r) : ∃ A, Manuscript.WithArea P ℱ r X A
FlagAreas.Manuscript.WithArea.partitions.{u_1} {n : ℕ} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} {ℱ : MeasureTheory.Filtration NNReal m} {r : Fin (n + 1)}
  {X : ℝ → Ω → Geometry.FullFlag (n + 1)} {A : ℝ → Ω → State (n + 1)} [MeasureTheory.IsProbabilityMeasure P]
  (h : Manuscript.WithArea P ℱ r X A) (hn : 0 < n) (a T : ℝ) (ht : 0 ≤ T) (M : Area.Mesh T) (j : Fin (n + 1)) :
  MeasureTheory.TendstoInMeasure P (Manuscript.areaSum a r j X M) Filter.atTop fun ω => (A T ω).ofLp j
FlagAreas.Manuscript.WithArea.unique.{u_1} {n : ℕ} {Ω : Type u_1} [m : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
  {ℱ : MeasureTheory.Filtration NNReal m} {r : Fin (n + 1)} {X : ℝ → Ω → Geometry.FullFlag (n + 1)}
  {A D : ℝ → Ω → State (n + 1)} [MeasureTheory.IsProbabilityMeasure P] (h : Manuscript.WithArea P ℱ r X A)
  (k : Manuscript.WithArea P ℱ r X D) (hn : 0 < n) : ∀ᵐ (ω : Ω) ∂P, ∀ (t : ℝ), 0 ≤ t → A t ω = D t ω
def FlagAreas.LocalMartingale.{u_1, u_2} : {Ω : Type u_1} →
  {E : Type u_2} →
    [m : MeasurableSpace Ω] →
      [inst : NormedAddCommGroup E] →
        [NormedSpace ℝ E] →
          MeasureTheory.Measure Ω → MeasureTheory.Filtration NNReal m → (ℝ → Ω → E) → (ℝ → Ω → E) → Prop :=
fun {Ω} {E} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] P ℱ F G =>
  ∃ N σ M,
    (∀ (t : NNReal), MeasureTheory.StronglyMeasurable (N t)) ∧
      (∀ᵐ (ω : Ω) ∂P, (Continuous fun t => N t ω) ∧ ∀ (t : NNReal), N t ω = compensated F G (↑t) ω) ∧
        ProbabilityTheory.IsPreLocalizingSequence ℱ.rightCont σ P ∧
          (∀ (k : ℕ), MeasureTheory.Martingale (M k) ℱ P) ∧
            ∀ᵐ (ω : Ω) ∂P, ∀ (k : ℕ) (t : NNReal), MeasureTheory.stoppedProcess N (σ k) t ω = M k t ω
~~~

## §4.2 · Localizing stopping times for the generator tests

[TeX lines 829–842](../paper/EJP2504-019-revised.tex#L829-L842)

[LocalTest.localizing_of_paths](../FlagAreas/Localizing.lean#L167) · [localizing_mono](../FlagAreas/Localizing.lean#L161) · [Manuscript.WithArea.polar_local](../FlagAreas/Manuscript/Speeds.lean#L213)

~~~lean
FlagAreas.LocalTest.localizing_of_paths.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
  {ℱ : MeasureTheory.Filtration NNReal m} {F G : ℝ → Ω → ℂ} (h : LocalTest P ℱ F G)
  (hf : ∀ᵐ (ω : Ω) ∂P, ContinuousOn (fun t => F t ω) (Set.Ici 0))
  (hg : ∀ᵐ (ω : Ω) ∂P, ContinuousOn (fun t => G t ω) (Set.Ici 0)) : LocalMartingale P ℱ F G
FlagAreas.localizing_mono.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
  {ℱ : MeasureTheory.Filtration NNReal m} {σ : ℕ → Ω → WithTop NNReal}
  (h : ProbabilityTheory.IsPreLocalizingSequence ℱ.rightCont σ P) :
  ProbabilityTheory.IsLocalizingSequence ℱ.rightCont (fun k ω => ⨅ j, ⨅ (_ : j ≥ k), σ j ω) P
FlagAreas.Manuscript.WithArea.polar_local.{u_1} {n : ℕ} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {ℱ : MeasureTheory.Filtration NNReal m}
  {r : Fin (n + 1)} {X : ℝ → Ω → Geometry.FullFlag (n + 1)} {A : ℝ → Ω → State (n + 1)}
  (h : Manuscript.WithArea P ℱ r X A) (hn : 0 < n) (f : Coord (n + 1) → Coord (n + 1) → ℂ)
  (hf : ∀ z ∈ Gaussian.orthant (n + 1), ContDiffAt ℝ 2 (Function.uncurry f) z) :
  LocalMartingale P ℱ (Patching.increment fun t ω => f (flagWeights X r t ω) (A t ω).ofLp) fun t ω =>
    jointGenerator f (flagWeights X r t ω) (A t ω).ofLp
~~~

## §4.3 · Fixed-frequency conditioning and the common realization

[TeX lines 907–921](../paper/EJP2504-019-revised.tex#L907-L921)

[Manuscript.conditional_transform](../FlagAreas/Manuscript/Transform.lean#L70) · [Manuscript.transform_sign](../FlagAreas/Manuscript/Rotation.lean#L36) · [Manuscript.realization](../FlagAreas/Manuscript.lean#L29)

~~~lean
FlagAreas.Manuscript.conditional_transform.{u_1} {n : ℕ} {x : Coord (n + 1)} {t : ℝ} {Ω : Type u_1}
  [m : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
  {ℱ : MeasureTheory.Filtration NNReal m} {r : Fin (n + 1)} {X : ℝ → Ω → Geometry.FullFlag (n + 1)}
  {A : ℝ → Ω → State (n + 1)} (hn : 0 < n) (p : Normal.Diffusion P ℱ X) (hx : Dirichlet.inside x)
  (hi : ∀ᵐ (ω : Ω) ∂P, (X 0 ω).weights r = x) (h : Manuscript.AreaLimit P r X A (1 / 2)) (ht : 0 < t)
  (u : Coord (n + 1)) :
  have Y := flagWeights X r t;
  have version := fun f =>
    Measurable f ∧
      ContinuousOn f {y | Dirichlet.inside y} ∧
        P[fun ω => Endpoint.phase u (A t ω) | Endpoint.given Y] =ᵐ[P] fun ω => f (Y ω);
  (∃ f, version f) ∧
    ∀ (f : Coord (n + 1) → ℂ),
      version f →
        ∀ (y : Coord (n + 1)),
          Dirichlet.inside y →
            f y = ↑(Manuscript.transform u x y t) ∧ 0 < Manuscript.transform u x y t ∧ Manuscript.transform u x y t ≤ 1
FlagAreas.Manuscript.transform_sign {n : ℕ} {u v : Coord (n + 1)} (h : ∀ (i : Fin (n + 1)), |u i| = |v i|)
  (x y : Coord (n + 1)) (t : ℝ) :
  Manuscript.transform u x y t = Real.exp (-(t / 2) * ((∑ i, u i) ^ 2 - (∑ i, v i) ^ 2)) * Manuscript.transform v x y t
FlagAreas.Manuscript.realization {n : ℕ} {r : Fin (n + 1)} {W : Geometry.FullFlag (n + 1)} (hn : 0 < n)
  (hw : W ∈ Normal.interior r) :
  ∃ μ X A,
    have P := ↑μ;
    have ℱ := Construction.history P;
    (∀ᵐ (ω : Construction.Sample (n + 1)) ∂P, X 0 ω = W) ∧
      Manuscript.WithArea P ℱ r X A ∧
        (∀ (D : ℝ → Construction.Sample (n + 1) → State (n + 1)),
            Manuscript.WithArea P ℱ r X D → ∀ᵐ (ω : Construction.Sample (n + 1)) ∂P, ∀ (t : ℝ), 0 ≤ t → A t ω = D t ω) ∧
          (∀ (a T : ℝ),
              0 ≤ T →
                ∀ (M : Area.Mesh T) (j : Fin (n + 1)),
                  MeasureTheory.TendstoInMeasure P (Manuscript.areaSum a r j X M) Filter.atTop fun ω =>
                    (A T ω).ofLp j) ∧
            JointProblem P ℱ (flagWeights X r) A ∧
              (∀ (t : ℝ),
                  0 < t →
                    ∀ (u : Coord (n + 1)),
                      have Y := flagWeights X r t;
                      P[fun ω => Endpoint.phase u (A t ω) | Endpoint.given Y] =ᵐ[P] fun ω =>
                        ↑(Manuscript.transform u (W.weights r) (Y ω) t)) ∧
                Filter.Tendsto (fun t => μ.map fun ω => t⁻¹ • A t ω) Filter.atTop (nhds (limitLaw (n + 1))) ∧
                  Manuscript.IndependentCauchy (limitLaw (n + 1))
~~~

## §5 · Common rotation and cancellation for the round metric

[TeX lines 1120–1129](../paper/EJP2504-019-revised.tex#L1120-L1129)

[Manuscript.winding_transform](../FlagAreas/Manuscript/Rotation.lean#L17) · [Manuscript.round_sign](../FlagAreas/Manuscript/Rotation.lean#L58)

~~~lean
FlagAreas.Manuscript.winding_transform {n : ℕ} {x y : Coord (n + 1)} {b t : ℝ} (hn : 0 < n) (hb : 0 < b) (ht : 0 < t)
  (hx : Dirichlet.inside x) (hy : Dirichlet.inside y) (u : State (n + 1)) :
  MeasureTheory.charFun ((Manuscript.windingKernel hn hb ht hx) y) u =
    ↑(Real.exp (-t * ∑ i, u.ofLp i ^ 2 + (2 - b ^ 2) * t / 2 * (∑ i, u.ofLp i) ^ 2)) *
      ↑(Manuscript.transform u.ofLp x y t)
FlagAreas.Manuscript.round_sign {n : ℕ} {x y : Coord (n + 1)} {t : ℝ} (hn : 0 < n) (ht : 0 < t)
  (hx : Dirichlet.inside x) (hy : Dirichlet.inside y) (u v : State (n + 1))
  (h : ∀ (i : Fin (n + 1)), |u.ofLp i| = |v.ofLp i|) :
  have K := Manuscript.windingKernel hn ⋯ ht hx;
  MeasureTheory.charFun (K y) u = MeasureTheory.charFun (K y) v
~~~

## §5 · Independent Brownian motions of arbitrary speeds

[TeX lines 1144–1148](../paper/EJP2504-019-revised.tex#L1144-L1148)

[Manuscript.WithArea.unequal_speeds](../FlagAreas/Manuscript/Speeds.lean#L41) · [Manuscript.WithArea.unequal_problem](../FlagAreas/Manuscript/Speeds.lean#L148) · [Manuscript.WithArea.unequal_limit](../FlagAreas/Manuscript/Speeds.lean#L172)

~~~lean
FlagAreas.Manuscript.WithArea.unequal_speeds.{u_1} {n : ℕ} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {ℱ : MeasureTheory.Filtration NNReal m}
  {r : Fin (n + 1)} {X : ℝ → Ω → Geometry.FullFlag (n + 1)} {A : ℝ → Ω → State (n + 1)}
  {β : Fin (n + 1) → NNReal → Ω → ℝ} (h : Manuscript.WithArea P ℱ r X A) (hn : 0 < n) (c : Coord (n + 1))
  (hβ : ∀ (i : Fin (n + 1)), ProbabilityTheory.IsBrownianReal (β i) P)
  (hm : ∀ (i : Fin (n + 1)) (t : NNReal), Measurable (β i t))
  (hind : ProbabilityTheory.iIndepFun (fun i => SkewProduct.realPath (β i)) P)
  (hx : ProbabilityTheory.IndepFun (Affine.flags X) (SkewProduct.inputPaths β) P) :
  ∃ 𝒢 V,
    Speeds.Diffusion c P 𝒢 V ∧
      (∃ K, (∀ (t : NNReal), ProbabilityTheory.IsMarkovKernel (K t)) ∧ Manuscript.StrongTransition P 𝒢 V K) ∧
        (∀ᵐ (ω : Ω) ∂P,
            ∀ (t : ℝ),
              0 ≤ t →
                ∀ (j : Fin (n + 1)),
                  V t ω j =
                    ↑√((X t ω).weights r j) * Complex.exp (↑((Manuscript.perturbed c A β t ω).ofLp j) * Complex.I)) ∧
          ∀ (f : Coord (n + 1) → Coord (n + 1) → ℂ),
            (∀ z ∈ Gaussian.orthant (n + 1), ContDiffAt ℝ 2 (Function.uncurry f) z) →
              Manuscript.GeneratorTest P 𝒢 (fun t ω => f (flagWeights X r t ω) (Manuscript.perturbed c A β t ω).ofLp)
                fun t ω =>
                angularGenerator (Speeds.torusCov c) f (flagWeights X r t ω) (Manuscript.perturbed c A β t ω).ofLp
def FlagAreas.Manuscript.perturbed.{u_1} : {n : ℕ} →
  {Ω : Type u_1} → Coord (n + 1) → (ℝ → Ω → State (n + 1)) → (Fin (n + 1) → NNReal → Ω → ℝ) → ℝ → Ω → State (n + 1) :=
fun {n} {Ω} c A β t ω => A t ω + WithLp.toLp 2 fun i => c i * β i t.toNNReal ω
structure FlagAreas.Speeds.Diffusion.{u_1} {n : ℕ} {Ω : Type u_1} [m : MeasurableSpace Ω] (c : Coord n)
  (P : MeasureTheory.Measure Ω) (ℱ : MeasureTheory.Filtration NNReal m) (V : ℝ → Ω → Geometry.Row n) : Prop
number of parameters: 7
fields:
  FlagAreas.Speeds.Diffusion.observed : ∀ (t : NNReal), Measurable (V ↑t)
  FlagAreas.Speeds.Diffusion.paths : ∀ᵐ (ω : Ω) ∂P, ContinuousOn (fun t => V t ω) (Set.Ici 0)
  FlagAreas.Speeds.Diffusion.sphere : ∀ (t : ℝ) (ω : Ω), Berger.OnSphere (V t ω)
  FlagAreas.Speeds.Diffusion.tests : ∀ (f : Geometry.Row n → ℂ),
      ContDiff ℝ 2 f → LocalTest P ℱ (fun t ω => f (V t ω)) fun t ω => Speeds.sphereGenerator c f (V t ω)
constructor:
  FlagAreas.Speeds.Diffusion.mk.{u_1} {n : ℕ} {Ω : Type u_1} [m : MeasurableSpace Ω] {c : Coord n}
    {P : MeasureTheory.Measure Ω} {ℱ : MeasureTheory.Filtration NNReal m} {V : ℝ → Ω → Geometry.Row n}
    (observed : ∀ (t : NNReal), Measurable (V ↑t)) (paths : ∀ᵐ (ω : Ω) ∂P, ContinuousOn (fun t => V t ω) (Set.Ici 0))
    (sphere : ∀ (t : ℝ) (ω : Ω), Berger.OnSphere (V t ω))
    (tests :
      ∀ (f : Geometry.Row n → ℂ),
        ContDiff ℝ 2 f → LocalTest P ℱ (fun t ω => f (V t ω)) fun t ω => Speeds.sphereGenerator c f (V t ω)) :
    Speeds.Diffusion c P ℱ V
def FlagAreas.Speeds.sphereGenerator : {n : ℕ} → Coord n → (Geometry.Row n → ℂ) → Geometry.Row n → ℂ :=
fun {n} c f z => Berger.generator (√2) f z + ∑ i, (↑(c i) ^ 2 - 2) / 2 * Speeds.torusSecond i f z
def FlagAreas.Speeds.torusSecond : {n : ℕ} → Fin n → (Geometry.Row n → ℂ) → Geometry.Row n → ℂ :=
fun {n} i f z => deriv (deriv fun s => f (Speeds.turnAt i z s)) 0
def FlagAreas.Speeds.torusCov : {n : ℕ} → Coord n → Cov n :=
fun {n} c j k => if j = k then c j ^ 2 / 2 else 0
FlagAreas.Manuscript.WithArea.unequal_problem.{u_1} {n : ℕ} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {ℱ : MeasureTheory.Filtration NNReal m}
  {r : Fin (n + 1)} {X : ℝ → Ω → Geometry.FullFlag (n + 1)} {A : ℝ → Ω → State (n + 1)}
  {β : Fin (n + 1) → NNReal → Ω → ℝ} (h : Manuscript.WithArea P ℱ r X A) (hn : 0 < n) (c : Coord (n + 1))
  (hβ : ∀ (i : Fin (n + 1)), ProbabilityTheory.IsBrownianReal (β i) P)
  (hm : ∀ (i : Fin (n + 1)) (t : NNReal), Measurable (β i t))
  (hind : ProbabilityTheory.iIndepFun (fun i => SkewProduct.realPath (β i)) P)
  (hx : ProbabilityTheory.IndepFun (Affine.flags X) (SkewProduct.inputPaths β) P) {x : Coord (n + 1)}
  (hi : ∀ᵐ (ω : Ω) ∂P, (X 0 ω).weights r = x) :
  ∃ 𝒢, AngularProblem (Speeds.torusCov c) P 𝒢 (flagWeights X r) (Manuscript.perturbed c A β)
FlagAreas.Manuscript.WithArea.unequal_limit.{u_1} {n : ℕ} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {ℱ : MeasureTheory.Filtration NNReal m}
  {r : Fin (n + 1)} {X : ℝ → Ω → Geometry.FullFlag (n + 1)} {A : ℝ → Ω → State (n + 1)}
  {β : Fin (n + 1) → NNReal → Ω → ℝ} (h : Manuscript.WithArea P ℱ r X A) (hn : 0 < n) (c : Coord (n + 1))
  (hβ : ∀ (i : Fin (n + 1)), ProbabilityTheory.IsBrownianReal (β i) P)
  (hm : ∀ (i : Fin (n + 1)) (t : NNReal), Measurable (β i t)) :
  Filter.Tendsto (fun t => P.toProbabilityMeasure.map fun ω => t⁻¹ • Manuscript.perturbed c A β t ω) Filter.atTop
      (nhds (limitLaw (n + 1))) ∧
    Manuscript.IndependentCauchy (limitLaw (n + 1))
~~~

## §5 · Densities with respect to uniform mass law and radians

[TeX lines 1202–1211](../paper/EJP2504-019-revised.tex#L1202-L1211)

[Manuscript.normalized_volume](../FlagAreas/Manuscript/Sphere.lean#L83) · [Manuscript.sphere_history](../FlagAreas/Manuscript/History.lean#L138) · [Manuscript.sphere_densities](../FlagAreas/Manuscript/Density.lean#L112) · [Manuscript.winding_characteristic](../FlagAreas/Manuscript/Density.lean#L59) · [Bridge.density_cont](../FlagAreas/Bridge/Density.lean#L84) · [Manuscript.windingLaw_cont](../FlagAreas/Manuscript/Density.lean#L27)

~~~lean
FlagAreas.Manuscript.normalized_volume {n : ℕ} {b : ℝ} (hb : 0 < b) :
  MeasureTheory.Measure.map BergerMetric.position (BergerMetric.probability (n + 1) ⋯) = Surface.normalized (n + 1) ∧
    MeasureTheory.Measure.map Geometry.masses (Surface.normalized (n + 1)) = Yor.uniform n
FlagAreas.Manuscript.sphere_history.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] {n : ℕ} {b : ℝ} {ℱ : MeasureTheory.Filtration NNReal m}
  {Y : ℝ → Ω → ↑(Surface.Sphere (n + 1))} {z : ↑(Surface.Sphere (n + 1))} {η : ℝ → Ω → State (n + 1)} (hn : 0 < n)
  (hb : 0 < b) (hne : ∀ (i : Fin (n + 1)), BergerMetric.position z i ≠ 0) (p : Manuscript.SphereBM b ⋯ P ℱ Y)
  (hi : ∀ᵐ (ω : Ω) ∂P, Y 0 ω = z) (e : Berger.Arguments P (BergerMetric.ambientPath Y) η) (T : NNReal)
  (u : Coord (n + 1)) :
  have L := Geometry.massPath (BergerMetric.ambientPath Y);
  P[fun ω => Complex.exp (↑(∑ j, ((η (↑T) ω).ofLp j - (η 0 ω).ofLp j) * u j) * Complex.I) | Gaussian.history L T] =ᵐ[P]
    fun ω => ↑(Real.exp (-∫ (s : ℝ) in 0..↑T, (∑ i, u i ^ 2 / L s ω i + (b ^ 2 - 1) * (∑ i, u i) ^ 2) / 2))
FlagAreas.Manuscript.sphere_densities.{u_1} {n : ℕ} {b t : ℝ} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {ℱ : MeasureTheory.Filtration NNReal m}
  {z : ↑(Surface.Sphere (n + 1))} {Y : ℝ → Ω → ↑(Surface.Sphere (n + 1))} {η : ℝ → Ω → State (n + 1)} (hn : 0 < n)
  (hb : 0 < b) (ht : 0 < t) (hne : ∀ (i : Fin (n + 1)), BergerMetric.position z i ≠ 0)
  (p : Manuscript.SphereBM b ⋯ P ℱ Y) (hi : ∀ᵐ (ω : Ω) ∂P, Y 0 ω = z)
  (e : Berger.Arguments P (BergerMetric.ambientPath Y) η) :
  have x := Geometry.masses (BergerMetric.position z);
  have L := fun ω => Geometry.masses (BergerMetric.position (Y t ω));
  have Z := fun ω => η t ω - η 0 ω;
  have U := (Yor.uniform n).withDensity fun y => ENNReal.ofReal (Manuscript.radialDensity t x y);
  have V := Manuscript.windingKernel hn hb ht ⋯;
  MeasureTheory.Measure.map (fun ω => (L ω, Z ω)) P = U.compProd V ∧
    MeasureTheory.Measure.map L P = U ∧
      ⇑(ProbabilityTheory.condDistrib Z L P) =ᵐ[U] ⇑V ∧
        ∀ (y : Coord (n + 1)),
          Dirichlet.inside y → V y = MeasureTheory.volume.withDensity fun a => ENNReal.ofReal (Bridge.pdf b t x y a)
def FlagAreas.Manuscript.radialDensity : {n : ℕ} → ℝ → Coord (n + 1) → Coord (n + 1) → ℝ :=
fun {n} t x y => Reduced.heat (JacobiProcess.shapes 0) (Reduced.drop x) (Reduced.drop y) (2 * t)
def FlagAreas.Bridge.pdf : {n : ℕ} → ℝ → ℝ → Coord n → Coord n → State n → ℝ :=
fun {n} b t x y => Inversion.inverse (Bridge.phi b t x y)
def FlagAreas.Bridge.phi : {n : ℕ} → ℝ → ℝ → Coord n → Coord n → State n → ℂ :=
fun {n} b t x y v => ↑(Bridge.ratio v.ofLp x y (rate v.ofLp + Berger.correction b v.ofLp) t)
FlagAreas.Manuscript.winding_characteristic {n : ℕ} {b t : ℝ} {x y : Coord (n + 1)} (hn : 0 < n) (hb : 0 < b)
  (ht : 0 < t) (hx : Dirichlet.inside x) (hy : Dirichlet.inside y) (v : State (n + 1)) :
  have K := Manuscript.windingKernel hn hb ht hx;
  MeasureTheory.charFun (K y) v = Bridge.phi b t x y v ∧
    ‖MeasureTheory.charFun (K y) v‖ ≤ Real.exp (-(t * ((min 1 (b ^ 2) * ∑ i, v.ofLp i ^ 2) / 2)))
FlagAreas.Bridge.density_cont {n : ℕ} (hn : 2 ≤ n) :
  ContinuousOn (fun p => Bridge.pdf p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    {p | p.1 ≠ 0 ∧ 0 < p.2.1 ∧ Dirichlet.inside p.2.2.1 ∧ Dirichlet.inside p.2.2.2.1}
FlagAreas.Manuscript.windingLaw_cont {n : ℕ} {b t : ℝ} {x : Coord (n + 1)} (hn : 0 < n) (hb : 0 < b) (ht : 0 < t)
  (hx : Dirichlet.inside x) : Continuous (Manuscript.windingLaw hn hb ht hx)
~~~

## §5 · Conditioning a return bridge at a fixed point

[TeX lines 1213–1235](../paper/EJP2504-019-revised.tex#L1213-L1235)

[Manuscript.bridge_exists](../FlagAreas/Manuscript/Loop.lean#L68) · [Manuscript.bridge_winding](../FlagAreas/Manuscript/Loop.lean#L82) · [Manuscript.bridge_probability](../FlagAreas/Manuscript/Loop.lean#L58)

~~~lean
FlagAreas.Manuscript.bridge_exists {n : ℕ} {z : ↑(Surface.Sphere (n + 1))} {b t : ℝ} (hn : 0 < n) (hb : 0 < b)
  (ht : 0 < t) (hne : ∀ (i : Fin (n + 1)), BergerMetric.position z i ≠ 0) :
  ∃ R Q,
    Pinned.Source b (BergerMetric.position z) ↑R ∧
      Pinned.LoopLaw (↑Q) b t (BergerMetric.position z) ∧
        (∀ (s : ℝ),
            0 ≤ s →
              s < t →
                MeasureTheory.Measure.map (Doob.observed (t / 2) s) ↑Q =
                  MeasureTheory.Measure.map (Doob.history s) (Doob.weighted b t s (BergerMetric.position z) ↑R)) ∧
          ∀ (k : Period.WindingIndex (n + 1)),
            (↑Q).real {ω | Geometry.wind (Pinned.loop (t / 2)) t ω = Manuscript.angle k} =
              Manuscript.bridgeProbability b t z k
FlagAreas.Manuscript.bridge_winding.{u_1} {n : ℕ} {z : ↑(Surface.Sphere (n + 1))} {b t : ℝ} {Ω : Type u_1}
  [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
  {R : MeasureTheory.Measure (Pinned.Path (n + 1))} [MeasureTheory.IsProbabilityMeasure R]
  {X : ℝ → Ω → Geometry.Row (n + 1)} (hn : 0 < n) (hb : 0 < b) (ht : 0 < t)
  (hne : ∀ (i : Fin (n + 1)), BergerMetric.position z i ≠ 0) (p : Pinned.Source b (BergerMetric.position z) R)
  (hx : ∀ᵐ (ω : Ω) ∂P, X t ω = BergerMetric.position z) (hm : ∀ (s : ℝ), 0 ≤ s → s ≤ t → Measurable (X s))
  (he :
    ∀ (s : ℝ),
      0 ≤ s →
        s < t →
          MeasureTheory.Measure.map (Doob.segment X s) P =
            MeasureTheory.Measure.map (Doob.history s) (Doob.weighted b t s (BergerMetric.position z) R))
  (k : Period.WindingIndex (n + 1)) :
  P.real {ω | Geometry.wind X t ω = Manuscript.angle k} = Manuscript.bridgeProbability b t z k
def FlagAreas.Manuscript.angle : {n : ℕ} → Period.WindingIndex n → State n :=
fun {n} k => WithLp.toLp 2 fun i => 2 * Real.pi * ↑(k i)
def FlagAreas.Manuscript.bridgeProbability : {n : ℕ} →
  ℝ → ℝ → ↑(Surface.Sphere (n + 1)) → Period.WindingIndex (n + 1) → ℝ :=
fun {n} b t z k =>
  have x := Geometry.masses (BergerMetric.position z);
  (2 * Real.pi) ^ (n + 1) * Manuscript.radialDensity t x x * Bridge.pdf b t x x (Manuscript.angle k) /
    BergerMetric.heat b t z z
FlagAreas.Manuscript.bridge_probability {n : ℕ} {z : ↑(Surface.Sphere (n + 1))} {b t : ℝ} (hn : 0 < n) (hb : 0 < b)
  (ht : 0 < t) (hne : ∀ (i : Fin (n + 1)), BergerMetric.position z i ≠ 0) :
  0 < BergerMetric.heat b t z z ∧
    (∀ (k : Period.WindingIndex (n + 1)), 0 ≤ Manuscript.bridgeProbability b t z k) ∧
      HasSum (Manuscript.bridgeProbability b t z) 1
~~~
