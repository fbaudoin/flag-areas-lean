# What remains to be done

The [revised manuscript](../paper/EJP2504-019-revised.tex) contains 13 lemmas,
propositions, theorems and corollaries. Each has related Lean results below.
**The main outstanding task is to verify the correspondence of the statements.**
The Lean kernel checks the formal statements and their proofs. A mathematical
review must still compare their definitions, hypotheses and conclusions with
the paper. No row below has been marked independently reviewed.

At [9d0ca61](https://github.com/fbaudoin/flag-areas-lean/commit/9d0ca61),
the build, tests and 1,630 named axiom checks passed. The separate inventory
covered 780 modules and found only `propext`, `Classical.choice` and
`Quot.sound`. See the [results guide](RESULTS.md) for supporting proofs.

## Priorities

1. **Review the main results first.** Start with §§4.3–4.4 and §5.
   For each row, record the reviewer, commit and either an exact match,
   a justified change of convention or a concrete missing implication.
   Check the proofs against the linked revision, including the statements
   in prose surrounding the numbered results.
2. **Check the new §5 proofs.** [The process identities](../FlagAreas/SkewProduct/Arguments.lean)
   allow supplied independent Brownian paths on the original spaces and
   any continuous arguments. Check that independence on the path σ-algebra
   and the generator convention for the sphere agree with the paper.
3. **Review the formal statements together.** [Manuscript.lean](../Manuscript.lean)
   prints them in paper order. Replace groups of supporting results with
   single theorems where a mathematical implication is still implicit.
   [verify.sh](../verify.sh) runs this file, the named audit, a full axiom
   inventory with import coverage and a kernel replay on every push.

## Statement checklist

Line links refer to the supplied TeX revision. Lean names omit the common
`FlagAreas` namespace. The last column gives the question to resolve in review.

| Manuscript | Lean starting points | Review question |
| --- | --- | --- |
| [§3.2 · affine SDE](../paper/EJP2504-019-revised.tex#L479) | [Driver.affine_entries](../FlagAreas/Driver/Entries.lean) | Check the skew-Hermitian basis against the convention in the paper. The entry sums now use one common Brownian family. |
| [§3.2 · covariations](../paper/EJP2504-019-revised.tex#L505) | [Variation.affine_entries](../FlagAreas/Affine/Manuscript.lean) | The three formulas include equal and distinct columns. Check the factor two built into HasBracket. |
| [§3.2 · flag Laplacian](../paper/EJP2504-019-revised.tex#L543) | [Affine.intrinsic](../FlagAreas/Affine/Laplacian.lean), [Affine.small_test](../FlagAreas/Affine/Laplacian.lean) | Check the reduced Wirtinger operator and the local extension argument. |
| [§3.3 · radial motion](../paper/EJP2504-019-revised.tex#L589) | [Polar.prescribed_radial](../FlagAreas/Polar/Manuscript.lean) | Check the signed increments and [the C² generator](../FlagAreas/Joint/Marginals.lean) for fixed initial masses. |
| [§4.1 · connection](../paper/EJP2504-019-revised.tex#L684) | [Bundle.connection](../FlagAreas/Joint/Manuscript.lean) | Check the tangent convention U A for skew-Hermitian A. |
| [§4.2 · horizontal lift](../paper/EJP2504-019-revised.tex#L794) | [Joint.small_lift](../FlagAreas/Joint/Reduced.lean) | Check the zero initial angles and the positive pivot in the explicit matrix. |
| [§4.2 · cylindrical generator](../paper/EJP2504-019-revised.tex#L829) | [Joint.small_test](../FlagAreas/Joint/Reduced.lean) | Review the explicit mixed coefficients. For a fixed flag the C² tests need no support restriction. |
| [§4.2 · masses and areas](../paper/EJP2504-019-revised.tex#L872) | [Gaussian.masses_and_areas](../FlagAreas/Joint/Masses.lean) | Compare the conditional covariance on radial history. The full positive-orthant C² test class is proved for fixed initial masses. |
| [§4.3 · endpoint transform](../paper/EJP2504-019-revised.tex#L907) | [TwoPoint.mass_transform](../FlagAreas/TwoPoint/Masses.lean) | Review the explicit display and the continuous-version interpretation below. |
| [§4.4 · joint area limit](../paper/EJP2504-019-revised.tex#L1029) | [Area.IsArea.cauchy](../FlagAreas/Area/Prescribed.lean) | Does the limit law have independent coordinates of scale n − 1 under precisely the stated starting assumptions? |
| [§5 · process identities](../paper/EJP2504-019-revised.tex#L1082) | [SkewProduct.argument_laws](../FlagAreas/SkewProduct/Arguments.lean) | Review the reduction from random initial flags to deterministic rows and the two independence assumptions. |
| [§5 · winding limit](../paper/EJP2504-019-revised.tex#L1131) | [Berger.Arguments.cauchy](../FlagAreas/SkewProduct/Arguments.lean) | Any fixed vector of initial arguments is allowed. Check the speed convention against the Berger metric. |
| [§5 · conditional winding probabilities](../paper/EJP2504-019-revised.tex#L1181) | [Yor.lattice](../FlagAreas/Yor/Density.lean) | Check the angular units, periodized density and normalization against the explicit [uniform law](../FlagAreas/Yor/Uniform.lean). |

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
  infinity. This permits unbounded C² functions and derivatives. It applies
  to a fixed starting flag for the cylindrical and affine formulas, and to
  fixed starting masses for the radial and mass–area formulas. For arbitrary
  random chart starts the compactly supported joint tests remain valid.
- **Conditional Gaussian law.** The kernel given the mass history through T
  is centered. Its covariance is T off the diagonal and the time integral
  of (1 − λⱼ)/λⱼ on the diagonal, as checked by
  [horizontal_covariance](../FlagAreas/Gaussian/Fourier.lean).

## Comparison of §§4.3–5

These are source comparisons by the implementing agent. Independent review
remains open.

- **§4.3.** [The conditional theorem](../FlagAreas/TwoPoint/Display.lean)
  uses n + 1 masses with n > 0. The final mass is retained as a coordinate,
  with the sum constrained to one. The Dirichlet shape is κ + 1/2, hence
  1 + |uᵢ|. The proof expands the gamma normalization, the two Jacobi kernels
  at 2t, and the exponential with the sum over ordered unequal pairs.
  [The transfer argument](../FlagAreas/TwoPoint/Masses.lean) only fixes
  initial masses. The starting flag may be random. [Uniqueness](../FlagAreas/TwoPoint/Unique.lean)
  uses positive probability in every relative neighborhood. Only the
  continuous interior version is determined at every interior endpoint.
- **§4.4.** [The left-sum theorem](../FlagAreas/Area/Prescribed.lean) assumes
  a chart-interior start almost surely and convergence of uniform left sums
  at every fixed time. It also proves convergence for arbitrary admissible
  partitions, without assuming continuity of the given area version.
  The same file proves coordinate independence and the marginal laws.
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

## Scope

The main area construction uses n ≥ 2 and positive initial pivot weights.
[Mixture.delayed_area](../FlagAreas/Mixture/Area.lean) handles arbitrary starts
after a fixed positive delay. [Scaling.flag](../FlagAreas/Scaling/Flag.lean)
extends the Cauchy limit to finite grids. Convergence in a path-space
topology would be a separate research question.

The TeX source is preserved as supplied. Typesetting it requires pdfLaTeX
and the [ejpecp class](https://ctan.org/pkg/ejpecp). The Lean build does
not require TeX.
