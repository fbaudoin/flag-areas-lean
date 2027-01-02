# Manuscript statements

Generated from [Manuscript.lean](../Manuscript.lean) with the pinned Lean toolchain.
Each block shows the elaborated theorem type and selected definitions.
In the reduced chart, Lean’s `n + 1` is the manuscript’s dimension `n`.
See [the comparison notes](REMAINING.md) for hypotheses and conventions.

## §3.2 · Affine stochastic equation

[TeX line 479](../paper/EJP2504-019-revised.tex#L479) · [Manuscript.affine_sde](../FlagAreas/Manuscript/Flag.lean#L27)

```lean
FlagAreas.Manuscript.affine_sde.{u_1} {n : ℕ} {Ω : Type u_1} [m : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] {ℱ : MeasureTheory.Filtration NNReal m} {r : Fin (n + 1)}
  {U : ℝ → Ω → ↥(Geometry.Frame (n + 1))} {V : ↥(Geometry.Frame (n + 1))} (hn : 0 < n) (hv : Geometry.InChart V r)
  (p : Geometry.ContinuousFrame P ℱ U) (hp : Geometry.MatrixProblem Geometry.direction P ℱ U)
  (hi : ∀ᵐ (ω : Ω) ∂P, U 0 ω = V) :
  Normal.Diffusion P ℱ (Geometry.projection U) ∧
    Driver.Inside P U r ∧
      ∃ B,
        Driver.Solution P ℱ U B 1 ↑(n + 1) ∧
          ProbabilityTheory.iIndepFun (Driver.path B) P ∧
            (∀ (i : Driver.Axes (n + 1)), ProbabilityTheory.IsBrownianReal (Driver.component B i) P) ∧
              (∀ (i j : Fin (n + 1)) (T : ℝ),
                  0 ≤ T →
                    ∀ (M : Area.Mesh T),
                      (MeasureTheory.TendstoInMeasure P (Algebra.conjugateBracket B i j i j M) Filter.atTop fun x =>
                          2 * ↑T) ∧
                        MeasureTheory.TendstoInMeasure P (Algebra.bracket B i j i j M) Filter.atTop fun x =>
                          if i = j then -2 * ↑T else 0) ∧
                ∀ (k : Fin n) (j : Fin (n + 1)) (T : ℝ),
                  0 ≤ T →
                    ∀ (M : Area.Mesh T),
                      MeasureTheory.TendstoInMeasure P (Driver.entrySum r (r.succAbove k) j U B M) Filter.atTop fun ω =>
                        Affine.small r (Geometry.projection U T ω) (k, j) -
                          Affine.small r (Geometry.projection U 0 ω) (k, j)
def FlagAreas.Driver.entrySum.{u_1} : {n : ℕ} →
  {Ω : Type u_1} →
    {T : ℝ} → Fin n → Fin n → Fin n → (ℝ → Ω → ↥(Geometry.Frame n)) → Driver.Noise n Ω → Area.Mesh T → ℕ → Ω → ℂ :=
fun {n} {Ω} {T} r k j U B M N x =>
  ∑ a ∈ Finset.range (M.size N),
    have t := M.time N a;
    have V := U t x;
    ∑ s,
      (↑V k s - Geometry.chart V r k j * ↑V r s) / ↑V r j *
        (Driver.matrixEntry B (M.time N (a + 1)) x s j - Driver.matrixEntry B t x s j)
```

## §3.2 · Quadratic covariations

[TeX line 505](../paper/EJP2504-019-revised.tex#L505) · [Manuscript.covariations](../FlagAreas/Manuscript/Flag.lean#L57)

```lean
FlagAreas.Manuscript.covariations.{u_1} {n : ℕ} {Ω : Type u_1} [m : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] {ℱ : MeasureTheory.Filtration NNReal m} {r : Fin (n + 1)}
  {X : ℝ → Ω → Geometry.FullFlag (n + 1)} (hn : 0 < n) (p : Normal.Diffusion P ℱ X)
  (hi : ∀ᵐ (ω : Ω) ∂P, X 0 ω ∈ Normal.interior r) (k b : Fin n) (j l : Fin (n + 1)) :
  (Manuscript.bracket P X r (k, j) (b, l) Variation.direct Variation.conjugate fun w =>
      (if j = l then 1 else 0) * (1 + ↑(Affine.radius w j)) *
        ((if k = b then 1 else 0) + w (k, j) * (starRingEnd ℂ) (w (b, j)))) ∧
    (Manuscript.bracket P X r (k, j) (b, l) Variation.direct Variation.direct fun w =>
        -(w (k, l) - w (k, j)) * (w (b, j) - w (b, l))) ∧
      Manuscript.bracket P X r (k, j) (b, l) Variation.conjugate Variation.conjugate fun w =>
        -((starRingEnd ℂ) (w (k, l)) - (starRingEnd ℂ) (w (k, j))) *
          ((starRingEnd ℂ) (w (b, j)) - (starRingEnd ℂ) (w (b, l)))
def FlagAreas.Manuscript.bracket.{u_1} : {n : ℕ} →
  {Ω : Type u_1} →
    [m : MeasurableSpace Ω] →
      MeasureTheory.Measure Ω →
        (ℝ → Ω → Geometry.FullFlag (n + 1)) →
          Fin (n + 1) → Affine.Slots n → Affine.Slots n → Variation.End → Variation.End → (Affine.Chart n → ℂ) → Prop :=
fun {n} {Ω} [MeasurableSpace Ω] P X r p q C E F =>
  ∀ (T : ℝ),
    0 ≤ T →
      ∀ (M : Area.Mesh T),
        MeasureTheory.TendstoInMeasure P
          (Variation.bracket C E (fun s ω => Affine.small r (X s ω) p) (fun s ω => Affine.small r (X s ω) q) M)
          Filter.atTop fun ω => ∫ (s : ℝ) in 0..T, 2 * F (Affine.small r (X s ω))
```

## §3.2 · Flag Laplacian

[TeX line 543](../paper/EJP2504-019-revised.tex#L543) · [Manuscript.flag_laplacian](../FlagAreas/Manuscript/Flag.lean#L80)

```lean
FlagAreas.Manuscript.flag_laplacian.{u_1} {n : ℕ} {Ω : Type u_1} [m : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] {ℱ : MeasureTheory.Filtration NNReal m} {r : Fin (n + 1)}
  {X : ℝ → Ω → Geometry.FullFlag (n + 1)} (hn : 0 < n) (p : Normal.Diffusion P ℱ X)
  (hi : ∀ᵐ (ω : Ω) ∂P, X 0 ω ∈ Normal.interior r) :
  (∀ (f : Affine.Chart n → ℂ),
      ContDiff ℝ 2 f →
        Manuscript.GeneratorTest P ℱ (fun t ω => f (Affine.small r (X t ω))) fun t ω =>
          Affine.laplacian f (Affine.small r (X t ω)) / 2) ∧
    ∀ Y ∈ Normal.interior r,
      ∀ (f g : Affine.Chart n → ℂ),
        ContDiffAt ℝ 2 f (Affine.small r Y) →
          ContDiffAt ℝ 2 g (Affine.small r Y) →
            (∀ᶠ (z : Affine.Chart n) in nhds (Affine.small r Y),
                ∀ Z ∈ Normal.interior r, Affine.small r Z = z → f z = g z) →
              Affine.laplacian f (Affine.small r Y) = Affine.laplacian g (Affine.small r Y)
def FlagAreas.Affine.laplacian : {n : ℕ} → (Affine.Chart n → ℂ) → Affine.Chart n → ℂ :=
fun {n} f w =>
  have H := fderiv ℝ (fderiv ℝ f) w;
  ∑ p,
    ∑ q,
      have a := (w (p.1, q.2) - w p) * (w (q.1, p.2) - w q);
      have b :=
        if p.2 = q.2 then (1 + ↑(Affine.radius w p.2)) * ((if p.1 = q.1 then 1 else 0) + w p * (starRingEnd ℂ) (w q))
        else 0;
      4 * b * Geometry.Wirtinger.db (Geometry.Wirtinger.firstZ H p) q -
          2 * a * Geometry.Wirtinger.dz (Geometry.Wirtinger.firstZ H p) q -
        2 * (starRingEnd ℂ) a * Geometry.Wirtinger.db (Geometry.Wirtinger.firstB H p) q
def FlagAreas.Manuscript.GeneratorTest.{u_1} : {Ω : Type u_1} →
  [m : MeasurableSpace Ω] →
    MeasureTheory.Measure Ω → MeasureTheory.Filtration NNReal m → (ℝ → Ω → ℂ) → (ℝ → Ω → ℂ) → Prop :=
fun {Ω} [MeasurableSpace Ω] P ℱ H L =>
  LocalTest P ℱ (Patching.increment H) L ∧ (LocalTest P ℱ H L ↔ MeasureTheory.Integrable (H 0) P)
def FlagAreas.Patching.increment.{u_1} : {Ω : Type u_1} → (ℝ → Ω → ℂ) → ℝ → Ω → ℂ :=
fun {Ω} F t x => F t x - F 0 x
def FlagAreas.LocalTest.{u_1, u_2} : {Ω : Type u_1} →
  {E : Type u_2} →
    [m : MeasurableSpace Ω] →
      [inst : NormedAddCommGroup E] →
        [NormedSpace ℝ E] →
          MeasureTheory.Measure Ω → MeasureTheory.Filtration NNReal m → (ℝ → Ω → E) → (ℝ → Ω → E) → Prop :=
fun {Ω} {E} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] P ℱ F G =>
  ∃ τ,
    (∀ᵐ (ω : Ω) ∂P, Filter.Tendsto (fun k => τ k ω) Filter.atTop Filter.atTop) ∧
      ∃ M,
        (∀ (k : ℕ), MeasureTheory.Martingale (M k) ℱ P) ∧
          ∀ᵐ (ω : Ω) ∂P, ∀ (k : ℕ) (t : NNReal), M k t ω = compensated F G (↑(min t (τ k ω))) ω
```

## §3.3 · Radial diffusion and Jacobi time change

[TeX line 589](../paper/EJP2504-019-revised.tex#L589) · [Manuscript.radial](../FlagAreas/Manuscript/Flag.lean#L93)

```lean
FlagAreas.Manuscript.radial.{u_1} {n : ℕ} {Ω : Type u_1} [m : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] {ℱ : MeasureTheory.Filtration NNReal m} {r : Fin (n + 1)}
  {X : ℝ → Ω → Geometry.FullFlag (n + 1)} (hn : 0 < n) (p : Normal.Diffusion P ℱ X)
  (hi : ∀ᵐ (ω : Ω) ∂P, X 0 ω ∈ Normal.interior r) :
  (∀ᵐ (ω : Ω) ∂P,
      ∀ (t : ℝ),
        0 ≤ t → ∀ (j : Fin (n + 1)), (X t ω).weights r j = 1 / (1 + Affine.radius (Affine.small r (X t ω)) j)) ∧
    JacobiProcess.Radial P ℱ (fun t ω => JacobiProcess.massPoint r (X t ω)) (JacobiProcess.shapes 0) ∧
      (∀ (f : Coord (n + 1) → ℂ),
          (∀ (y : Coord (n + 1)), (∀ (j : Fin (n + 1)), 0 < y j) → ContDiffAt ℝ 2 f y) →
            Manuscript.GeneratorTest P ℱ (fun t ω => f (flagWeights X r t ω)) fun t ω =>
              Polar.massGenerator f (flagWeights X r t ω)) ∧
        ∃ Y,
          Driver.Brownian P ℱ Y (Driver.off (n + 1)) ∧
            ProbabilityTheory.iIndepFun (fun i => Driver.path Y ↑i) P ∧
              (∀ (i : Driver.Upper (n + 1)), ProbabilityTheory.IsBrownianReal (Driver.component Y ↑i) P) ∧
                ∀ (j : Fin (n + 1)) (T : ℝ),
                  0 ≤ T →
                    ∀ (M : Area.Mesh T),
                      MeasureTheory.TendstoInMeasure P (Polar.radialSum r j X Y M) Filter.atTop fun ω =>
                        (X T ω).weights r j - (X 0 ω).weights r j -
                          ∫ (s : ℝ) in 0..T, 2 * (1 - ↑(n + 1) * (X s ω).weights r j)
def FlagAreas.Polar.radialSum.{u_1} : {n : ℕ} →
  {Ω : Type u_1} →
    {T : ℝ} → Fin n → Fin n → (ℝ → Ω → Geometry.FullFlag n) → Driver.Noise n Ω → Area.Mesh T → ℕ → Ω → ℝ :=
fun {n} {Ω} {T} r j X Y M N x =>
  ∑ b ∈ Finset.range (M.size N),
    ∑ i,
      have weightsAt := (X (M.time N b) x).weights r;
      2 * √(weightsAt i * weightsAt j) * Polar.gamma (Polar.deltaAt Y M N b x) i j
def FlagAreas.Polar.massGenerator : {n : ℕ} → (Coord n → ℂ) → Coord n → ℂ :=
fun {n} f x =>
  ∑ j, (↑(2 * x j * (1 - x j)) * D j (D j f) x + ↑(2 * (1 - ↑n * x j)) * D j f x) +
    ∑ j, ∑ k ∈ Finset.univ.erase j, ↑(-2 * x j * x k) * D k (D j f) x
```

## §4.1 · Connection form

[TeX line 684](../paper/EJP2504-019-revised.tex#L684) · [Bundle.connection](../FlagAreas/Joint/Manuscript.lean#L20)

```lean
FlagAreas.Bundle.connection {n : ℕ} (U : ↥(Geometry.Frame n)) :
  (∀ (D : Geometry.Mat n) (j : Fin n),
      ↑((Bundle.eta ↑U) D j) =
        (∑ i, ((starRingEnd ℂ) (↑U i j) * D i j - ↑U i j * (starRingEnd ℂ) (D i j))) / (2 * Complex.I)) ∧
    (∀ (D : Geometry.Mat n) (z : Geometry.Torus n),
        (Bundle.eta ↑(U * Geometry.phaseMatrix z)) (D * ↑(Geometry.phaseMatrix z)) = (Bundle.eta ↑U) D) ∧
      (∀ (i j : Fin n), (Bundle.eta ↑U) (↑U * Bundle.angle i) j = if j = i then 1 else 0) ∧
        ∀ (A : Geometry.Mat n), Geometry.Skew A → ((Bundle.eta ↑U) (↑U * A) = 0 ↔ Geometry.Horizontal A)
```

## §4.2 · Horizontal lift

[TeX line 794](../paper/EJP2504-019-revised.tex#L794) · [Manuscript.WithArea.horizontal_lift](../FlagAreas/Manuscript/Joint.lean#L25)

```lean
FlagAreas.Manuscript.WithArea.horizontal_lift.{u_1} {n : ℕ} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {ℱ : MeasureTheory.Filtration NNReal m}
  {r : Fin (n + 1)} {X : ℝ → Ω → Geometry.FullFlag (n + 1)} {A : ℝ → Ω → State (n + 1)}
  (h : Manuscript.WithArea P ℱ r X A) (hn : 0 < n) :
  ∃ U,
    Geometry.ContinuousFrame P ℱ U ∧
      Geometry.MatrixProblem Geometry.horizontalDir P ℱ U ∧
        (∀ (T : ℝ),
            0 ≤ T →
              ∀ (M : Area.Mesh T) (j : Fin (n + 1)),
                MeasureTheory.TendstoInMeasure P (Area.meshSum (Bundle.step (1 / 2) j) U M) Filter.atTop fun x => 0) ∧
          ∀ᵐ (ω : Ω) ∂P,
            A 0 ω = 0 ∧
              ∀ (t : ℝ),
                0 ≤ t →
                  Geometry.projection U t ω = X t ω ∧
                    ∀ (j : Fin (n + 1)),
                      have w := Affine.small r (X t ω);
                      have b := Complex.exp (↑((A t ω).ofLp j) * Complex.I) / ↑√(1 + Affine.radius w j);
                      ↑(U t ω) r j = b ∧ ∀ (i : Fin n), ↑(U t ω) (r.succAbove i) j = b * w (i, j)
def FlagAreas.Manuscript.areaStep : {n : ℕ} → Fin (n + 1) → Affine.Chart n → Affine.Chart n → ℝ :=
fun {n} j z w => -(∑ i, (starRingEnd ℂ) (z (i, j)) * (w (i, j) - z (i, j))).im / (1 + Affine.radius z j)
def FlagAreas.Manuscript.areaSum.{u_1} : {n : ℕ} →
  {Ω : Type u_1} →
    ℝ → Fin (n + 1) → Fin (n + 1) → (ℝ → Ω → Geometry.FullFlag (n + 1)) → {T : ℝ} → Area.Mesh T → ℕ → Ω → ℝ :=
fun {n} {Ω} a r j X {T} M N ω =>
  ∑ k ∈ Finset.range (M.size N),
    have z := Affine.small r (X (M.time N k) ω);
    have w := Affine.small r (X (M.time N (k + 1)) ω);
    (1 - a) * Manuscript.areaStep j z w - a * Manuscript.areaStep j w z
structure FlagAreas.Manuscript.WithArea.{u_1} {n : ℕ} {Ω : Type u_1} [m : MeasurableSpace Ω]
  (P : MeasureTheory.Measure Ω) (ℱ : MeasureTheory.Filtration NNReal m) (r : Fin (n + 1))
  (X : ℝ → Ω → Geometry.FullFlag (n + 1)) (A : ℝ → Ω → State (n + 1)) : Prop
number of parameters: 8
fields:
  FlagAreas.Manuscript.WithArea.diffusion : Normal.Diffusion P ℱ X
  FlagAreas.Manuscript.WithArea.initial : ∀ᵐ (ω : Ω) ∂P, X 0 ω ∈ Normal.interior r
  FlagAreas.Manuscript.WithArea.continuous : ∀ᵐ (ω : Ω) ∂P, ContinuousOn (fun t => A t ω) (Set.Ici 0)
  FlagAreas.Manuscript.WithArea.adapted : ∀ (t : NNReal), Measurable (A ↑t)
  FlagAreas.Manuscript.WithArea.integral : Manuscript.AreaLimit P r X A (1 / 2)
constructor:
  FlagAreas.Manuscript.WithArea.mk.{u_1} {n : ℕ} {Ω : Type u_1} [m : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {ℱ : MeasureTheory.Filtration NNReal m} {r : Fin (n + 1)} {X : ℝ → Ω → Geometry.FullFlag (n + 1)}
    {A : ℝ → Ω → State (n + 1)} (diffusion : Normal.Diffusion P ℱ X)
    (initial : ∀ᵐ (ω : Ω) ∂P, X 0 ω ∈ Normal.interior r)
    (continuous : ∀ᵐ (ω : Ω) ∂P, ContinuousOn (fun t => A t ω) (Set.Ici 0))
    (adapted : ∀ (t : NNReal), Measurable (A ↑t)) (integral : Manuscript.AreaLimit P r X A (1 / 2)) :
    Manuscript.WithArea P ℱ r X A
```

## §4.2 · Joint generator

[TeX line 829](../paper/EJP2504-019-revised.tex#L829) · [Manuscript.WithArea.cylindrical](../FlagAreas/Manuscript/Cylindrical.lean#L82)

```lean
FlagAreas.Manuscript.WithArea.cylindrical.{u_1} {n : ℕ} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {ℱ : MeasureTheory.Filtration NNReal m}
  {r : Fin (n + 1)} {X : ℝ → Ω → Geometry.FullFlag (n + 1)} {A : ℝ → Ω → State (n + 1)}
  (h : Manuscript.WithArea P ℱ r X A) (hn : 0 < n) :
  have Z := Manuscript.cylinderPath r X A;
  (∀ᵐ (ω : Ω) ∂P, ContinuousOn (fun s => Z s ω) (Set.Ici 0)) ∧
    (∃ K, (∀ (t : NNReal), ProbabilityTheory.IsMarkovKernel (K t)) ∧ Manuscript.StrongTransition P ℱ Z K) ∧
      ∀ (F : Joint.SmallSpace n → ℂ),
        ContDiff ℝ 2 F →
          Manuscript.GeneratorTest P ℱ (fun t ω => F (Affine.small r (X t ω), (A t ω).ofLp)) fun t ω =>
            Joint.smallGenerator F (Affine.small r (X t ω)) (A t ω).ofLp
def FlagAreas.Joint.smallGenerator : {n : ℕ} → (Joint.SmallSpace n → ℂ) → Affine.Chart n → Coord (n + 1) → ℂ :=
fun {n} F z a =>
  have H := fderiv ℝ (fderiv ℝ F) (z, a);
  Affine.laplacian (fun w => F (w, a)) z / 2 +
      (∑ j, ∑ k, ↑(if j = k then Affine.radius z j else 1) * (H (Joint.turn j)) (Joint.turn k)) / 2 +
    ∑ j,
      have L := H.flip (Joint.turn j) ∘SL ContinuousLinearMap.inl ℝ (Affine.Chart n) (Coord (n + 1));
      ∑ p,
        have b := if p.2 = j then -Complex.I * (1 + ↑(Affine.radius z j)) * z p else Complex.I * (z (p.1, j) - z p);
        b * Geometry.Wirtinger.dz L p + (starRingEnd ℂ) b * Geometry.Wirtinger.db L p
def FlagAreas.Manuscript.StrongTransition.{u_1, u_2} : {Ω : Type u_1} →
  {E : Type u_2} →
    [m : MeasurableSpace Ω] →
      [inst : MeasurableSpace E] →
        MeasureTheory.Measure Ω →
          MeasureTheory.Filtration NNReal m → (ℝ → Ω → E) → (NNReal → ProbabilityTheory.Kernel E E) → Prop :=
fun {Ω} {E} [MeasurableSpace Ω] [MeasurableSpace E] P ℱ Z K =>
  ∀ (τ : Ω → NNReal) (D : Set Ω),
    Normal.Known ℱ τ Set.univ →
      Normal.Known ℱ τ D →
        ∀ (t : NNReal),
          MeasureTheory.Measure.map (fun ω => Z (↑(τ ω) + ↑t) ω) (P.restrict D) =
            (MeasureTheory.Measure.map (fun ω => Z (↑(τ ω)) ω) (P.restrict D)).bind ⇑(K t)
```

## §4.2 · Radial process and Gaussian conditional law

[TeX line 872](../paper/EJP2504-019-revised.tex#L872) · [Manuscript.WithArea.polar](../FlagAreas/Manuscript/Cylindrical.lean#L96)

```lean
FlagAreas.Manuscript.WithArea.polar.{u_1} {n : ℕ} {Ω : Type u_1} [m : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] {ℱ : MeasureTheory.Filtration NNReal m} {r : Fin (n + 1)}
  {X : ℝ → Ω → Geometry.FullFlag (n + 1)} {A : ℝ → Ω → State (n + 1)} (h : Manuscript.WithArea P ℱ r X A) (hn : 0 < n) :
  have Y := flagWeights X r;
  have Z := Manuscript.polarPath r X A;
  (∀ᵐ (ω : Ω) ∂P, ContinuousOn (fun s => Z s ω) (Set.Ici 0)) ∧
    (∃ K, (∀ (t : NNReal), ProbabilityTheory.IsMarkovKernel (K t)) ∧ Manuscript.StrongTransition P ℱ Z K) ∧
      (∀ (s : NNReal) (t : ℝ) (ht : 0 < t) (B : Set Ω),
          MeasurableSet B →
            MeasureTheory.Measure.map (Z (↑s + t)) (P.restrict B) =
              (MeasureTheory.Measure.map (Z ↑s) (P.restrict B)).bind ⇑(Manuscript.polarTransition hn ht)) ∧
        (∀ (f : Coord (n + 1) → Coord (n + 1) → ℂ),
            (∀ z ∈ Gaussian.orthant (n + 1), ContDiffAt ℝ 2 (Function.uncurry f) z) →
              Manuscript.GeneratorTest P ℱ (fun t ω => f (Y t ω) (A t ω).ofLp) fun t ω =>
                jointGenerator f (Y t ω) (A t ω).ofLp) ∧
          ∀ (T : NNReal),
            0 < T →
              ∀ᵐ (ω : Ω) ∂P,
                Gaussian.Centered ((Gaussian.kernel P Y A T) ω) (Manuscript.sigma Y (↑T) ω) ∧
                  Variation.Definite (Manuscript.sigma Y (↑T) ω)
def FlagAreas.jointGenerator : {n : ℕ} → (Coord n → Coord n → ℂ) → Coord n → Coord n → ℂ :=
fun {n} f x a =>
  ∑ j,
      (↑(2 * x j * (1 - x j)) * D j (D j fun y => f y a) x + ↑(2 * (1 - ↑n * x j)) * D j (fun y => f y a) x +
        ↑((1 - x j) / (2 * x j)) * D j (D j (f x)) a) +
    ∑ j, ∑ k ∈ Finset.univ.erase j, (↑(-2 * x j * x k) * D k (D j fun y => f y a) x + 1 / 2 * D k (D j (f x)) a)
def FlagAreas.Manuscript.sigma.{u_1} : {n : ℕ} → {Ω : Type u_1} → (ℝ → Ω → Coord n) → ℝ → Ω → Fin n → Fin n → ℝ :=
fun {n} {Ω} Y T ω i j => if i = j then ∫ (s : ℝ) in 0..T, (1 - Y s ω i) / Y s ω i else T
def FlagAreas.Manuscript.polarTransition : {n : ℕ} →
  {t : ℝ} → 0 < n → 0 < t → ProbabilityTheory.Kernel (Manuscript.PolarState n) (Manuscript.PolarState n) :=
fun {n} {t} hn ht =>
  Manuscript.update ((Manuscript.massStep n t).compProd (Manuscript.angleStep hn ht)) Manuscript.advance ⋯
```

## §4.3 · Conditional transform

[TeX line 907](../paper/EJP2504-019-revised.tex#L907) · [Manuscript.WithArea.endpoint_distribution](../FlagAreas/Manuscript/Kernel.lean#L131)

```lean
FlagAreas.Manuscript.WithArea.endpoint_distribution.{u_1} {n : ℕ} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {ℱ : MeasureTheory.Filtration NNReal m}
  {r : Fin (n + 1)} {X : ℝ → Ω → Geometry.FullFlag (n + 1)} {A : ℝ → Ω → State (n + 1)} {x : Coord (n + 1)} {t : ℝ}
  (h : Manuscript.WithArea P ℱ r X A) (hn : 0 < n) (hx : Dirichlet.inside x) (hi : ∀ᵐ (ω : Ω) ∂P, (X 0 ω).weights r = x)
  (ht : 0 < t) :
  have Y := flagWeights X r t;
  have K := Manuscript.endpointKernel hn hx ht;
  have μ := fun y => Manuscript.endpointLaw x y t;
  ⇑(ProbabilityTheory.condDistrib (A t) Y P) =ᵐ[MeasureTheory.Measure.map Y P] ⇑K ∧
    ContinuousOn μ {z | Dirichlet.inside z} ∧
      ∀ (y : Coord (n + 1)),
        Dirichlet.inside y →
          K y = ↑(μ y) ∧
            (∀ (u : State (n + 1)),
                MeasureTheory.charFun (K y) u = ↑(Manuscript.transform u.ofLp x y t) ∧
                  0 < Manuscript.transform u.ofLp x y t ∧ Manuscript.transform u.ofLp x y t ≤ 1) ∧
              (∀ (ε : ℕ → ℝ),
                  (∀ (j : ℕ), 0 < ε j) →
                    Filter.Tendsto ε Filter.atTop (nhds 0) →
                      ∃ ν,
                        (∀ (j : ℕ), ↑(ν j) = MeasureTheory.Measure.map (A t) P[|Y ⁻¹' Metric.ball y (ε j)]) ∧
                          Filter.Tendsto ν Filter.atTop (nhds (μ y))) ∧
                ∀ (ν : Coord (n + 1) → MeasureTheory.ProbabilityMeasure (State (n + 1))),
                  ContinuousOn ν {z | Dirichlet.inside z} →
                    (⇑(ProbabilityTheory.condDistrib (A t) Y P) =ᵐ[MeasureTheory.Measure.map Y P] fun z => ↑(ν z)) →
                      ν y = μ y
def FlagAreas.Manuscript.transform : {n : ℕ} → Coord (n + 1) → Coord (n + 1) → Coord (n + 1) → ℝ → ℝ :=
fun {n} u x y t =>
  have q := fun v => Reduced.heat (JacobiProcess.shapes v) (Reduced.drop x) (Reduced.drop y) (2 * t);
  have W := fun v => Reduced.weight (JacobiProcess.shapes v) (Reduced.drop y);
  (Real.exp (-↑n * t * ∑ j, |u j| - t / 2 * ∑ j, ∑ k ∈ Finset.univ.erase j, (u j * u k + |u j * u k|)) *
        ∏ j, (x j / y j) ^ (|u j| / 2)) *
      (q u / q 0) *
    (W u / W 0)
```

## §4.4 · Joint area limit

[TeX line 1029](../paper/EJP2504-019-revised.tex#L1029) · [Manuscript.area_limit](../FlagAreas/Manuscript/Joint.lean#L84)

```lean
FlagAreas.Manuscript.area_limit.{u_1} {n : ℕ} {Ω : Type u_1} [m : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] {ℱ : MeasureTheory.Filtration NNReal m} {r : Fin (n + 1)}
  {X : ℝ → Ω → Geometry.FullFlag (n + 1)} {A : ℝ → Ω → State (n + 1)} (hn : 0 < n) (p : Normal.Diffusion P ℱ X)
  (hi : ∀ᵐ (ω : Ω) ∂P, X 0 ω ∈ Normal.interior r) (s : Manuscript.AreaLimit P r X A (1 / 2)) :
  Filter.Tendsto (fun t => P.toProbabilityMeasure.map fun ω => t⁻¹ • A t ω) Filter.atTop (nhds (limitLaw (n + 1))) ∧
    Manuscript.IndependentCauchy (limitLaw (n + 1))
def FlagAreas.Manuscript.IndependentCauchy : {n : ℕ} → MeasureTheory.ProbabilityMeasure (State (n + 1)) → Prop :=
fun {n} μ =>
  ProbabilityTheory.iIndepFun (fun j x => x.ofLp j) ↑μ ∧
    ∀ (j : Fin (n + 1)),
      have ν := MeasureTheory.Measure.map (fun x => x.ofLp j) ↑μ;
      ν = ProbabilityTheory.cauchyMeasure 0 ↑n ∧ ∀ (v : ℝ), MeasureTheory.charFun ν v = ↑(Real.exp (-↑n * |v|))
```

## §5 · Joint process laws

[TeX line 1082](../paper/EJP2504-019-revised.tex#L1082) · [Manuscript.WithArea.process_laws](../FlagAreas/Manuscript/Sphere.lean#L40)

```lean
FlagAreas.Manuscript.WithArea.process_laws.{u_1, u_2, u_3} {n : ℕ} {Ω : Type u_1} {Γ : Type u_2} {Δ : Type u_3}
  [m : MeasurableSpace Ω] [k : MeasurableSpace Γ] [l : MeasurableSpace Δ] {P : MeasureTheory.Measure Ω}
  {Q : MeasureTheory.Measure Γ} {R : MeasureTheory.Measure Δ} [MeasureTheory.IsProbabilityMeasure P]
  [MeasureTheory.IsProbabilityMeasure Q] [MeasureTheory.IsProbabilityMeasure R] {ℱ : MeasureTheory.Filtration NNReal m}
  {𝒢 : MeasureTheory.Filtration NNReal k} {ℋ : MeasureTheory.Filtration NNReal l} {r : Fin (n + 1)}
  {X : ℝ → Ω → Geometry.FullFlag (n + 1)} {A : ℝ → Ω → State (n + 1)} {z : ↑(Surface.Sphere (n + 1))}
  {Y : ℝ → Γ → ↑(Surface.Sphere (n + 1))} {V : ℝ → Δ → ↑(Surface.Sphere (n + 1))} (h : Manuscript.WithArea P ℱ r X A)
  (hn : 0 < n) (hne : ∀ (j : Fin (n + 1)), BergerMetric.position z j ≠ 0)
  (hx0 : ∀ᵐ (ω : Ω) ∂P, (X 0 ω).weights r = Geometry.masses (BergerMetric.position z))
  (q : Manuscript.SphereBM (√2) Manuscript.WithArea.process_laws._proof_1 Q 𝒢 Y) (hj : ∀ᵐ (y : Γ) ∂Q, Y 0 y = z)
  (d : Manuscript.SphereBM 1 ⋯ R ℋ V) (hk : ∀ᵐ (v : Δ) ∂R, V 0 v = z) {η : ℝ → Γ → State (n + 1)}
  {ξ : ℝ → Δ → State (n + 1)} (hy : Berger.Arguments Q (BergerMetric.ambientPath Y) η)
  (hv : Berger.Arguments R (BergerMetric.ambientPath V) ξ) {β : Fin (n + 1) → NNReal → Ω → ℝ}
  (hβ : ∀ (i : Fin (n + 1)), ProbabilityTheory.IsBrownianReal (β i) P)
  (hm : ∀ (i : Fin (n + 1)) (t : NNReal), Measurable (β i t))
  (hind : ProbabilityTheory.iIndepFun (fun i => SkewProduct.realPath (β i)) P)
  (hx : ProbabilityTheory.IndepFun (Affine.flags X) (SkewProduct.inputPaths β) P) {D : NNReal → Δ → ℝ}
  (hd : ProbabilityTheory.IsBrownianReal D R) (hm' : ∀ (t : NNReal), Measurable (D t))
  (hiD : ProbabilityTheory.IndepFun (BergerMetric.path V) (SkewProduct.realPath D) R) :
  have middle := fun y t => (Geometry.masses (BergerMetric.position (Y (↑t) y)), η (↑t) y - η 0 y);
  MeasureTheory.Measure.map (fun ω t => ((X (↑t) ω).weights r, WithLp.toLp 2 fun j => (A (↑t) ω).ofLp j + √2 * β j t ω))
        P =
      MeasureTheory.Measure.map middle Q ∧
    MeasureTheory.Measure.map middle Q =
      MeasureTheory.Measure.map
        (fun v t =>
          (Geometry.masses (BergerMetric.position (V (↑t) v)),
            WithLp.toLp 2 fun j => (ξ (↑t) v).ofLp j - (ξ 0 v).ofLp j + D t v))
        R
def FlagAreas.Berger.Arguments.{u_1} : {n : ℕ} →
  {Ω : Type u_1} →
    [m : MeasurableSpace Ω] → MeasureTheory.Measure Ω → (ℝ → Ω → Geometry.Row n) → (ℝ → Ω → State n) → Prop :=
fun {n} {Ω} [MeasurableSpace Ω] P Z η =>
  ∀ᵐ (ω : Ω) ∂P,
    ContinuousOn (fun t => η t ω) (Set.Ici 0) ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ (j : Fin n), ↑‖Z t ω j‖ * Complex.exp (↑((η t ω).ofLp j) * Complex.I) = Z t ω j
```

## §5 · Winding limit

[TeX line 1131](../paper/EJP2504-019-revised.tex#L1131) · [Manuscript.winding_limit](../FlagAreas/Manuscript/Sphere.lean#L64)

```lean
FlagAreas.Manuscript.winding_limit.{u_2} {n : ℕ} {Γ : Type u_2} [k : MeasurableSpace Γ] {Q : MeasureTheory.Measure Γ}
  [MeasureTheory.IsProbabilityMeasure Q] {𝒢 : MeasureTheory.Filtration NNReal k} {z : ↑(Surface.Sphere (n + 1))}
  {Y : ℝ → Γ → ↑(Surface.Sphere (n + 1))} (hn : 0 < n) {b : ℝ} (hb : 0 < b) (p : Manuscript.SphereBM b ⋯ Q 𝒢 Y)
  (hi : ∀ᵐ (ω : Γ) ∂Q, Y 0 ω = z) (hne : ∀ (j : Fin (n + 1)), BergerMetric.position z j ≠ 0) {a : State (n + 1)}
  (ha :
    ∀ (j : Fin (n + 1)),
      ↑‖BergerMetric.position z j‖ * Complex.exp (↑(a.ofLp j) * Complex.I) = BergerMetric.position z j) :
  have arguments := fun η => Berger.Arguments Q (BergerMetric.ambientPath Y) η ∧ ∀ᵐ (ω : Γ) ∂Q, η 0 ω = a;
  (∀ᵐ (ω : Γ) ∂Q, ∀ (t : ℝ), 0 ≤ t → ∀ (j : Fin (n + 1)), BergerMetric.position (Y t ω) j ≠ 0) ∧
    (∃ η, arguments η) ∧
      ∀ (η : ℝ → Γ → State (n + 1)),
        arguments η →
          Filter.Tendsto (fun t => Q.toProbabilityMeasure.map fun ω => t⁻¹ • η t ω) Filter.atTop
              (nhds (limitLaw (n + 1))) ∧
            Manuscript.IndependentCauchy (limitLaw (n + 1))
```

## §5 · Conditional probabilities on the angular lattice

[TeX line 1181](../paper/EJP2504-019-revised.tex#L1181) · [Yor.lattice](../FlagAreas/Yor/Density.lean#L81)

```lean
FlagAreas.Yor.lattice.{u_1} {n : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] {X : Ω → Coord (n + 1)} {Y : Ω → State (n + 1)} {U : Coord (n + 1) → ENNReal}
  {V : Coord (n + 1) → State (n + 1) → ENNReal} (hx : Measurable X) (hy : Measurable Y) (hu : Measurable U)
  (hv : Measurable (Function.uncurry V)) (hr : MeasureTheory.Measure.map X P = (Yor.uniform n).withDensity U)
  (hc :
    ∀ᵐ (x : Coord (n + 1)) ∂MeasureTheory.Measure.map X P,
      (ProbabilityTheory.condDistrib Y X P) x = MeasureTheory.volume.withDensity (V x))
  {p : Geometry.Row (n + 1) → ENNReal} (hp : Measurable p)
  (hd : MeasureTheory.Measure.map (fun ω => Yor.absolute (X ω) (Y ω)) P = (Surface.normalized (n + 1)).withDensity p) :
  ∀ᵐ (w : Geometry.Row (n + 1)) ∂Surface.normalized (n + 1),
    have x := Geometry.masses w;
    have K := (ProbabilityTheory.condDistrib Y (fun ω => Yor.absolute (X ω) (Y ω)) P) w;
    Dirichlet.inside x ∧
      (∃ a, (∀ (j : Fin (n + 1)), a.ofLp j ∈ Set.Ico 0 (2 * Real.pi)) ∧ Yor.absolute x a = w) ∧
        ∀ (a : State (n + 1)),
          Yor.absolute x a = w →
            have θ := fun k => a + (2 * Real.pi) • WithLp.toLp 2 fun i => ↑(k i);
            p w = ENNReal.ofReal ((2 * Real.pi) ^ (n + 1)) * (U x * ∑' (k : Fin (n + 1) → ℤ), V x (θ k)) ∧
              (0 < p w →
                (∀ (k : Fin (n + 1) → ℤ),
                    K {θ k} = ENNReal.ofReal ((2 * Real.pi) ^ (n + 1)) * (U x * V x (θ k)) / p w) ∧
                  ∑' (k : Fin (n + 1) → ℤ), K {θ k} = 1)
def FlagAreas.Yor.uniform : (n : ℕ) → MeasureTheory.Measure (Coord (n + 1)) :=
fun n => MeasureTheory.Measure.map Reduced.lift (↑n.factorial • MeasureTheory.volume.restrict (Reduced.region n))
```
