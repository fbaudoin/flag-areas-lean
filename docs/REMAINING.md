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
2. **Check the new §5 proofs.** The [universal representation](../FlagAreas/SkewProduct/Universal.lean)
   now compares prescribed diffusions on three arbitrary probability spaces.
   A horizontal lift with the required initial row recovers the continuous
   area at every time almost surely. Sphere path-law uniqueness transfers
   nonvanishing from the reference model. The two independent noise inputs
   are realized by product measures. Review the identification with noises
   already supplied on an arbitrary common space.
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
| [§3.2 · affine SDE](../paper/EJP2504-019-revised.tex#L479) | [Driver.Solution.affine](../FlagAreas/Driver/Ratios.lean) | Does expansion in the skew-Hermitian basis recover each matrix entry with the paper’s scaling? |
| [§3.2 · covariations](../paper/EJP2504-019-revised.tex#L505) | [Variation.flag](../FlagAreas/Variation/Flag.lean) | Do the three increment-product limits match the signs and conjugations for equal and distinct columns? |
| [§3.2 · flag Laplacian](../paper/EJP2504-019-revised.tex#L543) | [Geometry.unitary_affine_generator](../FlagAreas/Geometry/AffineGenerator.lean), [Atlas.problem_iff](../FlagAreas/Atlas/Tests.lean) | How do local smooth extensions and compactly supported tests give the same operator, including the factor of one half? |
| [§3.3 · radial motion](../paper/EJP2504-019-revised.tex#L589) | [Polar.radial_equation](../FlagAreas/Polar/Radial.lean), [JacobiProcess.flag_radial](../FlagAreas/JacobiProcess/Speed.lean) | Does antisymmetry of the real drivers give the displayed signs and the Jacobi clock at twice the elapsed time? |
| [§4.1 · connection](../paper/EJP2504-019-revised.tex#L684) | [Bundle.invariant, angular and kernel](../FlagAreas/Bundle/Connection.lean) | Do the vertical normalization, torus action and horizontal kernel agree with the displayed one-form? |
| [§4.2 · horizontal lift](../paper/EJP2504-019-revised.tex#L794) | [Joint.flag_area](../FlagAreas/Joint/Tests.lean), [Transport.exists_lift](../FlagAreas/Transport/Main.lean) | Does choosing the positive-pivot initial frame give exactly the paper’s zero initial angles? |
| [§4.2 · cylindrical generator](../paper/EJP2504-019-revised.tex#L829) | [Joint.generator_eq](../FlagAreas/Joint/Generator.lean), [Polar.coupled](../FlagAreas/Polar/Flag.lean), [Variation.flag_cross](../FlagAreas/Variation/Cross.lean) | Do the real Hessian and complex derivative conventions give the same mixed terms? |
| [§4.2 · masses and areas](../paper/EJP2504-019-revised.tex#L872) | [Geometry.horizontal_squares](../FlagAreas/SquaresProblem.lean), [Variation.flag_polar](../FlagAreas/Variation/Polar.lean), [Gaussian.flag_whole](../FlagAreas/Gaussian/Whole.lean) | Is the full test class covered, and does conditioning on radial history through the horizon give the claimed covariance? |
| [§4.3 · endpoint transform](../paper/EJP2504-019-revised.tex#L907) | [TwoPoint.conditional_transform](../FlagAreas/TwoPoint/Display.lean) | Review the explicit display and the continuous-version interpretation below. |
| [§4.4 · joint area limit](../paper/EJP2504-019-revised.tex#L1029) | [polar_flag_sde](../FlagAreas/PolarArea.lean), [TwoPoint.area_limit](../FlagAreas/TwoPoint/Stable.lean) | Does the limit law have independent coordinates of scale n − 1 under precisely the stated starting assumptions? |
| [§5 · process identities](../paper/EJP2504-019-revised.tex#L1082) | [SkewProduct.universal](../FlagAreas/SkewProduct/Universal.lean) | Check the product-space realization of independent noises. The theorem uses equal initial masses and continuous winding increments. |
| [§5 · winding limit](../paper/EJP2504-019-revised.tex#L1131) | [Berger.Diffusion.winding_limit](../FlagAreas/SkewProduct/WindingLimit.lean) | Any fixed vector of initial arguments is allowed. Check the speed convention against the Berger metric. |
| [§5 · conditional winding probabilities](../paper/EJP2504-019-revised.tex#L1181) | [Yor.conditional_atoms](../FlagAreas/Yor/Manuscript.lean) | Check the identification of the zero-tilt Dirichlet measure with uniform simplex probability and of the normalized surface measure with spherical volume. |

## Comparison of §§4.3–5

These are source comparisons by the implementing agent. Independent review
remains open.

- **§4.3.** [The conditional theorem](../FlagAreas/TwoPoint/Display.lean)
  uses n + 1 masses with n > 0. The final mass is retained as a coordinate,
  with the sum constrained to one. The Dirichlet shape is κ + 1/2, hence
  1 + |uᵢ|. The proof expands the gamma normalization, the two Jacobi kernels
  at 2t, and the exponential with the sum over ordered unequal pairs.
  [The lift argument](../FlagAreas/TwoPoint/Prescribed.lean) gives a version
  for a prescribed flag process. [Uniqueness](../FlagAreas/TwoPoint/Unique.lean)
  uses positive probability in every relative neighborhood. Only the
  continuous interior version is determined at every interior endpoint.
- **§4.4.** [TwoPoint.area_limit](../FlagAreas/TwoPoint/Stable.lean) assumes
  a chart-interior start almost surely, continuous area paths and convergence
  of the stochastic sums. The starting flag may be random.
  [limitLaw](../FlagAreas/LimitLaw.lean) is the pushforward of the product
  of centered Cauchy measures by the Euclidean coordinate identification.
  Its joint characteristic function is exp(−(n−1)∑ⱼ|uⱼ|).
- **§5.** The representation uses continuous winding increments. The
  [limit proof](../FlagAreas/SkewProduct/WindingLimit.lean) adds back any
  deterministic initial vector before division by time. The resulting shift
  tends to zero. The [last lemma](../FlagAreas/Yor/Manuscript.lean) takes
  absolute angles in radians and applies to all representatives of the same
  point with interior masses, including the paper's half-open cube. One
  exceptional set for normalized spherical volume suffices for all integer
  indices. The displayed multiplier is (2π)ⁿ and the denominator must be
  positive.

## Scope

The main area construction uses n ≥ 2 and positive initial pivot weights.
[Mixture.delayed_area](../FlagAreas/Mixture/Area.lean) handles arbitrary starts
after a fixed positive delay. [Scaling.flag](../FlagAreas/Scaling/Flag.lean)
extends the Cauchy limit to finite grids. Convergence in a path-space
topology would be a separate research question.

The TeX source is preserved as supplied. Typesetting it requires pdfLaTeX
and the [ejpecp class](https://ctan.org/pkg/ejpecp). The Lean build does
not require TeX.
