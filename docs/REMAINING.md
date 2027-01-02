# Manuscript comparison and remaining work

The [revised manuscript](../paper/EJP2504-019-revised.tex) has thirteen
numbered results. Each has a single Lean theorem below. The
[review sheet](STATEMENTS.md) shows their types and selected definitions
without requiring a local Lean installation. The
[realization theorem](../FlagAreas/Manuscript.lean) constructs one model
for the stochastic integral, mass–area problem, transform and limit.

## What remains

1. **Human review of the statements.** The [review record](REVIEW.md) has one
   row for each of the thirteen results, for the core definitions and for
   the passage on unequal speeds. An AI comparison is recorded there.
   **No row has been signed off by a mathematician yet.** Start with §§4.3–5.
2. **Check the starting conditions and test classes.** In particular,
   compare fixed starting masses with a fixed starting flag, and the
   choice of continuous conditional version with a formula at one endpoint.
3. **Review the surrounding prose.** In particular check the density and
   bridge argument after the final lemma against the
   [supporting statements](SUPPLEMENT.md).

The unequal-speed construction in [lines 1144–1148](../paper/EJP2504-019-revised.tex#L1144-L1148)
is now proved, including the sphere-valued generator. See
[Unequal coordinate speeds](#other-passages-to-review) below.

The [verification script](../verify.sh) runs the examples, compares the
printed statements with the review sheet, checks the named results,
inventories all project declarations and replays the kernel proofs.
[The source check](../checks/manuscript.py) pins the TeX revision and
tests the paper and Lean links. [The Lean check](../checks/Appendix.lean)
resolves each of the 38 names in the imported environment, verifies it is a
theorem and locates its source module and line. These checks cannot decide
whether a definition captures the paper's intended meaning.

## Statement checklist

Line links refer to the supplied TeX revision. Lean names omit the common
`FlagAreas` namespace. The last column gives the question to resolve in review.

| Manuscript | Lean theorem | Review question |
| --- | --- | --- |
| [§3.2 · affine SDE](../paper/EJP2504-019-revised.tex#L479) | [Manuscript.affine_sde](../FlagAreas/Manuscript/Flag.lean#L27) | Check the skew-Hermitian basis against the convention in the paper. The entry sums now use one common Brownian family. |
| [§3.2 · covariations](../paper/EJP2504-019-revised.tex#L505) | [Manuscript.covariations](../FlagAreas/Manuscript/Flag.lean#L57) | The three formulas include equal and distinct columns. Check the factor two in Manuscript.bracket. |
| [§3.2 · flag Laplacian](../paper/EJP2504-019-revised.tex#L543) | [Manuscript.flag_laplacian](../FlagAreas/Manuscript/Flag.lean#L80) | Check the reduced Wirtinger operator and the local extension argument. |
| [§3.3 · radial motion](../paper/EJP2504-019-revised.tex#L589) | [Manuscript.radial](../FlagAreas/Manuscript/Flag.lean#L93) | Check the signed increments, Jacobi time and drift for random initial masses. |
| [§4.1 · connection](../paper/EJP2504-019-revised.tex#L684) | [Bundle.connection](../FlagAreas/Joint/Manuscript.lean#L20) | Check the tangent convention U A for skew-Hermitian A. |
| [§4.2 · horizontal lift](../paper/EJP2504-019-revised.tex#L794) | [Manuscript.WithArea.horizontal_lift](../FlagAreas/Manuscript/Joint.lean#L25) | Check the zero initial angles and the positive pivot in the explicit matrix. |
| [§4.2 · cylindrical generator](../paper/EJP2504-019-revised.tex#L829) | [Manuscript.WithArea.cylindrical](../FlagAreas/Manuscript/Cylindrical.lean#L82) | Review the explicit mixed coefficients. Check centering for unbounded C² tests at random starts. |
| [§4.2 · masses and areas](../paper/EJP2504-019-revised.tex#L872) | [Manuscript.WithArea.polar](../FlagAreas/Manuscript/Cylindrical.lean#L96) | Compare the conditional covariance on radial history. The positive-orthant tests allow random initial masses. |
| [§4.3 · endpoint transform](../paper/EJP2504-019-revised.tex#L907) | [Manuscript.WithArea.endpoint_distribution](../FlagAreas/Manuscript/Kernel.lean#L131) | Review the explicit display and the continuous-version interpretation below. |
| [§4.4 · joint area limit](../paper/EJP2504-019-revised.tex#L1029) | [Manuscript.area_limit](../FlagAreas/Manuscript/Joint.lean#L84) | Does the limit law have independent coordinates of scale n − 1 under precisely the stated starting assumptions? |
| [§5 · process identities](../paper/EJP2504-019-revised.tex#L1082) | [Manuscript.WithArea.process_laws](../FlagAreas/Manuscript/Sphere.lean#L40) | Review the reduction from random initial flags to deterministic rows and the two independence assumptions. |
| [§5 · winding limit](../paper/EJP2504-019-revised.tex#L1131) | [Manuscript.winding_limit](../FlagAreas/Manuscript/Sphere.lean#L64) | Any fixed vector of initial arguments is allowed. Check the speed convention against the Berger metric. |
| [§5 · conditional winding probabilities](../paper/EJP2504-019-revised.tex#L1181) | [Yor.lattice](../FlagAreas/Yor/Density.lean#L81) | Check the angular units, periodized density and normalization against the explicit [uniform law](../FlagAreas/Yor/Uniform.lean). |

## Comparison of §§3–4.2

- **Affine coordinates.** The proof allows any pivot row r. The manuscript
  uses the last row. Its ratio with itself is one and its variation vanishes.
  [Omitting the pivot](../FlagAreas/Affine/Omit.lean) gives exactly the
  remaining rows, in order. With n + 1 columns the reduced chart has n rows.
  The complex Itô sums are proved by testing their real and imaginary parts.
  The [driver entries](../FlagAreas/Driver/Coordinates.lean) above the
  diagonal are Bᵢⱼ + iBⱼᵢ. A diagonal entry is i√2 Bᵢᵢ. Lean checks
  [independence of the entire paths](../FlagAreas/Driver/Independence.lean)
  and identifies every active coordinate with a standard real Brownian
  motion. The [increment estimate](../FlagAreas/Driver/Estimate.lean)
  bounds the variance of real bracket sums by a constant times elapsed
  time times mesh size.
  The negative product of coordinate differences in the pure bracket
  vanishes for equal columns. The mixed bracket vanishes for distinct columns.
- **Laplacian.** The proof uses local agreement on the chart image in a ball.
  The second derivative along every unitary flow is unchanged by switching
  extensions. The intrinsic Laplacian is twice the stochastic generator.
  The reduced formula has coefficients 4, −2 and −2. The two pure
  coefficients vanish for equal columns. Local agreement on the image
  suffices, even without a globally defined smooth flag function.
- **Radial motion.** For i < j the upper-triangular increment drives mass j
  with positive sign and mass i with negative sign. The diagonal is zero.
  The drift of coordinate j is 2(1 − nλⱼ) in dimension n.
- **Connection and lift.** The one-form is evaluated on actual tangent vectors.
  The reduced formula states the pivot entry separately. Its normalization is the square root of one plus
  the squared norm off the pivot. The initial winding is zero almost surely.
- **Mixed derivatives.** In the joint generator, the coefficient for row k,
  column m and angle j is i(wₖⱼ − wₖₘ) for m ≠ j and −i(1 + |wⱼ|²)wₖⱼ
  for m = j. Its conjugate multiplies the conjugate Wirtinger derivative.
  The angular covariance is one off the diagonal and |wⱼ|² on the diagonal.

- **Test classes.** [The stopping proof](../FlagAreas/Patching/Unbounded.lean)
  bounds the compensated test up to a sequence of exit times tending to
  infinity. For a random initial flag, [freeze the initial test
  value](../FlagAreas/Patching/Centered.lean) as an extra coordinate and
  truncate it locally. Then for each C² test H and generator L, the process
  H(t) − H(0) − ∫₀ᵗ L(s) ds is a local martingale. The uncentered process
  H(t) − ∫₀ᵗ L(s) ds is a local martingale exactly when H(0) is integrable.
  [The four cases](../FlagAreas/Joint/Random.lean) cover affine coordinates,
  coordinates with areas, masses, and masses with areas. No support
  restriction is required. At deterministic starts the initial value is
  integrable automatically.
- **Meaning of local martingale.** [LocalTest](../FlagAreas/Localization.lean)
  allows arbitrary random times and does not ask for stopping times.
  [LocalTest.localizing](../FlagAreas/Localizing.lean) shows that this is no
  weaker when the compensated process N has continuous paths. Let M be the
  martingale that agrees with N stopped at the random time τ. Let σ be the
  infimum of the times in a countable dense set at which M and N differ.
  Then σ ≥ τ, σ is a stopping time of the right-continuous filtration, and
  N stopped at σ is M itself. No optional stopping theorem is used. These
  times tend to infinity, and [their running infima](../FlagAreas/Localizing.lean)
  form a nondecreasing localizing sequence. That N stopped at the running
  infima is again a martingale follows from optional stopping, which is not
  formalized here. [WithArea.polar_local](../FlagAreas/Manuscript/Speeds.lean)
  applies the result to the mass and area tests of §4.2.
- **Markov properties.** [The cylindrical process](../FlagAreas/Manuscript/Cylindrical.lean)
  is continuous and strong Markov with respect to the given filtration.
  [The proof](../FlagAreas/Manuscript/Flow.lean) reads the future from the
  stopped horizontal frame and its independent multiplicative increments.
  [The stopped value](../FlagAreas/Manuscript/Stopping.lean) uses left
  approximations, so no right continuity of the filtration is required.
  [The mass–area process](../FlagAreas/Manuscript/PolarStopping.lean)
  is also strong Markov. Its state determines the pivot row by multiplying
  the square roots of the masses by the phases from the areas. Completing
  that row to any unitary frame gives the same future row for the same
  matrix increments.
  [The polar transition](../FlagAreas/Manuscript/Markov.lean) is explicit
  at deterministic times. First sample the final masses from the Jacobi
  kernel at twice the elapsed time. Then add an increment with the law in
  §4.3 for the two masses. The [conditional law](../FlagAreas/Manuscript/Past.lean)
  remains valid given the entire past and the final masses.
- **Conditional Gaussian law.** The kernel given the mass history through T
  is centered. Its covariance is T off the diagonal and the time integral
  of (1 − λⱼ)/λⱼ on the diagonal, as checked by
  [horizontal_covariance](../FlagAreas/Gaussian/Fourier.lean).

## Comparison of §§4.3–5

These are source comparisons by the implementing agent. Independent review
remains open.

- **§4.3.** [The conditional theorem](../FlagAreas/TwoPoint/Display.lean)
  uses n + 1 masses with n > 0. [The reduced formula](../FlagAreas/Manuscript/Transform.lean)
  drops the last coordinate in both heat kernels and both densities.
  The sum constraint recovers the omitted mass. The Dirichlet shape is κ + 1/2, hence
  1 + |uᵢ|. The proof expands the gamma normalization, the two Jacobi kernels
  at 2t, and the exponential with the sum over ordered unequal pairs.
  [The transfer argument](../FlagAreas/TwoPoint/Masses.lean) only fixes
  initial masses. The starting flag may be random. [Uniqueness](../FlagAreas/TwoPoint/Unique.lean)
  uses positive probability in every relative neighborhood.
  [The endpoint law](../FlagAreas/Manuscript/Endpoint.lean) is the same
  weak limit for every sequence of positive ball radii tending to zero.
  It varies weakly continuously in both mass vectors and positive time.
  [The kernel proof](../FlagAreas/Manuscript/Kernel.lean) identifies
  Mathlib’s regular conditional distribution up to a single null set of
  endpoints. The characteristic function of its continuous version has
  the stated value at **every** interior endpoint, for all frequencies.
  Changing a conditional distribution at a null endpoint need not preserve
  that continuity. The [fixed-frequency statement](../FlagAreas/Manuscript/Transform.lean)
  also works with only convergence in probability of the symmetric sums.
- **§4.4.** [The left-sum theorem](../FlagAreas/Area/Prescribed.lean) assumes
  a chart-interior start almost surely and convergence of uniform left sums
  at every fixed time. It also proves convergence for arbitrary admissible
  partitions, without assuming continuity of the given area version.
  [The symmetric-sum proof](../FlagAreas/Manuscript/Area.lean) derives
  the same integral from the negative imaginary part of the one-form.
  The left-sum theorem also gives coordinate independence and the marginal laws.
  [limitLaw](../FlagAreas/LimitLaw.lean) is the pushforward of the product
  of centered Cauchy measures by the Euclidean coordinate identification.
  Its joint characteristic function is exp(−(n−1)∑ⱼ|uⱼ|).
- **§5.** [The row-law proof](../FlagAreas/SkewProduct/RowLaw.lean) uses a
  horizontal lift with positive initial pivot. Its row is determined by the
  masses. This permits random initial flags. The Brownian inputs are
  independent of the flag path and round sphere path respectively. The
  area is taken in a continuous version. Subtracting the initial angle
  removes the choice of continuous lift on every coordinate. The
  [limit proof](../FlagAreas/SkewProduct/WindingLimit.lean) adds back any
  deterministic initial vector before division by time. The resulting shift
  tends to zero.
- **§5, final lemma.** With n + 1 masses, [uniform probability](../FlagAreas/Yor/Uniform.lean)
  on the first n coordinates is n! times Lebesgue measure on the open
  simplex. The last coordinate is one minus their sum. Lean proves this
  law equals the image of normalized spherical volume under squared moduli.
  [The lattice formula](../FlagAreas/Yor/Density.lean) uses absolute angles
  in radians. A representative exists in the half-open cube and every
  representative gives the same periodized density. The multiplier is
  (2π) raised to the number of masses. On one full-measure set the formula
  holds simultaneously for all indices, and at positive density the atom
  probabilities sum to one.

### Consistency checks across §§4.2, 4.3 and 5

The [sign and rotation identities](../FlagAreas/Manuscript/Rotation.lean)
give two checks that do not require evaluating a heat kernel numerically.

1. For frequencies u and v with equal coordinatewise absolute values,
   write S(u) for the sum of the coordinates. The §4.3 transforms satisfy
   F(u) = exp(−t(S(u)² − S(v)²)/2) F(v). Lean proves this by expanding the
   ordered double sums. The same factor can be read from the off-diagonal
   entries t of the §4.2 covariance matrix. For example, changing (a, −a)
   to (a, a) multiplies the transform by exp(−2ta²).
2. In [lines 1120–1129](../paper/EJP2504-019-revised.tex#L1120-L1129)
   the factor taking the area transform to the winding transform is
   exp(−t∑ⱼ uⱼ² + (2 − μ²)t S(u)²/2). At μ = √2 only the independent
   Brownian factor remains. At μ = 1 the sign dependence cancels exactly.
   Lean proves this cancellation at every pair of interior mass vectors.

### After the final lemma

- [Lines 1202–1211](../paper/EJP2504-019-revised.tex#L1202).
  [Manuscript.sphere_densities](../FlagAreas/Manuscript/Density.lean) starts
  with any solution of the intrinsic Berger martingale problem at a fixed
  regular point and any continuous choice of arguments. The radial density
  U is the reduced Jacobi kernel at 2t relative to uniform probability.
  The conditional density V of the argument increment uses Lebesgue measure
  in radians. The joint law disintegrates as U times this conditional law.
  [Manuscript.sphere_history](../FlagAreas/Manuscript/History.lean)
  conditions on all radial observations through time t. The exponent is
  minus half the time integral of ∑ⱼ uⱼ²/λⱼ + (μ² − 1)(∑ⱼ uⱼ)².
  The identity holds almost surely for each fixed time and frequency.
  The proof transfers the conditional expectation through equality of
  path laws by testing events in the radial history.
  The Fourier inversion formula gives a continuous version at every interior
  mass vector. The absolute characteristic function is bounded by
  exp(−t min(1, μ²) ∑ⱼ uⱼ² / 2).
- [Lines 1213–1235](../paper/EJP2504-019-revised.tex#L1213).
  [Manuscript.bridge_exists and bridge_winding](../FlagAreas/Manuscript/Loop.lean)
  construct a return bridge and give the same answer for any measurable
  process with the prescribed Doob laws on all proper initial segments
  and the specified final point. In the paper’s dimension n, the probability
  of winding 2πk is (2π)ⁿ U(λ⁰) V(λ⁰, 2πk) / p(t, x, x). The denominator
  is the heat kernel relative to normalized Berger volume. The proof of
  `bridge_probability` gives its strict positivity, nonnegativity of the
  atoms and their sum of one. This argument treats a fixed return point
  directly, where an almost-everywhere conditional law alone would not suffice.

### Other passages to review

- [Two remarks after the flag Laplacian](../paper/EJP2504-019-revised.tex#L562-L581).
  [Projective.column](../FlagAreas/Projective/Column.lean) gives each
  column’s martingale problem. [Projective.dependent](../FlagAreas/Projective/Support.lean)
  rules out independence of distinct columns at each positive time.
  [Projective.isometry](../FlagAreas/Projective/Metric.lean) relates the
  trace metric to half the product Fubini–Study metric.
- [Unequal coordinate speeds](../paper/EJP2504-019-revised.tex#L1144-L1148).
  The [angular generator](../FlagAreas/Angular.lean) takes a matrix B of
  coefficients of second derivatives. Relative to the area generator use
  B = diag(μⱼ²/2). Relative to the speed √2 construction the difference
  is diag((μⱼ² − 2)/2).
  [Manuscript.WithArea.unequal_speeds](../FlagAreas/Manuscript/Speeds.lean)
  starts from any flag Brownian motion with its area and independent
  Brownian motions βⱼ. For all real μⱼ it gives a continuous adapted
  process on the sphere with squared moduli λⱼ and arguments θⱼ + μⱼβⱼ.
  This process is strong Markov and solves the martingale problem with
  generator [sphereGenerator](../FlagAreas/Speeds/Sphere.lean), which is the
  generator at speed √2 plus ½∑ⱼ(μⱼ² − 2)∂²/∂θⱼ². The pair (λ, θ + μβ)
  solves the martingale problem for angularGenerator with the stated B.
  The βⱼ are independent of the flag path only. They need not be adapted to
  the given filtration, so the theorem uses the filtration generated by the
  rotated horizontal lift.
  [unequal_problem](../FlagAreas/Manuscript/Speeds.lean) supplies the
  hypothesis of [angular_limit](../FlagAreas/Winding.lean) when the starting
  masses are fixed. [unequal_limit](../FlagAreas/Manuscript/Speeds.lean)
  proves the Cauchy limit directly and does not use independence.
  A common rotation by one scalar Brownian motion has a different covariance
  matrix. The proof multiplies the [horizontal lift](../FlagAreas/Speeds/Prescribed.lean)
  by independent diagonal rotations. [One column at a time](../FlagAreas/Speeds/Law.lean)
  this gives a matrix martingale problem with the listed speeds, which is then
  [transferred](../FlagAreas/Speeds/Transfer.lean) through equality of path laws.
- [Euclidean windings and Spitzer’s theorem](../paper/EJP2504-019-revised.tex#L1150-L1177).
  [Brownian.windings](../FlagAreas/Lamperti/Windings.lean) treats the
  random clock for a prescribed complex Brownian motion.
  [Planar.joint and Planar.limits](../FlagAreas/Planar/Joint.lean) connect
  the vector of stochastic integrals to the limits. Dividing by the clock
  gives scale n − 1. Multiplying by 2/log t gives scale one.
  [Brownian.spitzer](../FlagAreas/Lamperti/Spitzer.lean) treats a single
  coordinate, including the planar case.

## Scope

The main area construction uses n ≥ 2 and positive initial pivot weights.
[Mixture.delayed_area](../FlagAreas/Mixture/Area.lean) handles arbitrary starts
after a fixed positive delay. [Scaling.flag](../FlagAreas/Scaling/Flag.lean)
extends the Cauchy limit to finite grids. Convergence in a path-space
topology would be a separate research question.

The TeX source is preserved as supplied. Typesetting it requires pdfLaTeX
and the [ejpecp class](https://ctan.org/pkg/ejpecp). The Lean build does
not require TeX.
