# Brownian motion and stochastic areas on complex full flag manifolds

Lean 4 project for the paper by Fabrice Baudoin, Nizar Demni, Teije Kuijper and Jing Wang.
References follow the [revised manuscript](paper/flag-manifolds.tex).
Read the [13 Lean statements in paper order](docs/STATEMENTS.md),
[25 supporting statements](docs/SUPPLEMENT.md), and
[comparison notes and remaining work](docs/REMAINING.md). The
[review record](docs/REVIEW.md) lists what has been compared and by whom.

To use the manuscript theorems directly, import the following module.

```lean
import FlagAreas.Manuscript

#check FlagAreas.Manuscript.realization
#check FlagAreas.Manuscript.WithArea.endpoint_distribution
#check FlagAreas.Manuscript.area_limit
#check FlagAreas.Manuscript.WithArea.process_laws
```

[The realization theorem](FlagAreas/Manuscript.lean) gives one probability
space and a continuous adapted area process, unique up to indistinguishability.
For a diffusion on a prescribed space, use
[`Manuscript.area_exists`](FlagAreas/Manuscript/Area.lean).

**Joint area limit.** For a flag Brownian motion started in the affine chart, the
joint law of the stochastic areas divided by time converges to the product of
$n$ centered Cauchy laws of scale $n-1$, for $n\ge 2$. At frequency $u$ the limiting characteristic function is

$$
\lim_{t\to\infty}\mathbb E\exp\left(i\langle u,\theta(t)\rangle/t\right)
=\exp\left(-(n-1)\sum_{j=1}^n |u_j|\right).
$$

[Guide to results](docs/RESULTS.md) · [Lean entry point](FlagAreas.lean) · [Axiom check](Audit.lean)

## Main theorem

[`polar_flag_sde`](FlagAreas/PolarArea.lean) starts
from $n\ge2$ and a nested flag whose pivot weights are all positive.
Lean constructs the probability law, filtration, flag diffusion and
adapted area process with almost surely continuous trajectories.

1. The projected nested flags stay in the chart almost surely and solve
   the affine martingale problem of §3 for compactly supported $C^2$ tests.
2. The area sums in §4.1 converge in probability at each fixed time to a
   measurable random vector, for every deterministic sequence of partitions
   with vanishing mesh and every fixed choice of endpoint weights.
3. The flag coordinates and areas solve the joint martingale problem
   of §4.2. At each fixed time $T$, conditional on the radial observations
   through $T$, the area vector has a centered Gaussian law almost surely.
   Its covariance has off-diagonal entries $T$ and diagonal entries
   $\int_0^T (1-Y_j(s))/Y_j(s)\,ds$. This includes singular covariances.
   For every fixed finite grid through $T$, the conditional law of the
   successive increments is a product of centered Gaussians. Each covariance
   is the difference of the integrated matrices at the interval endpoints.
4. At every positive time and frequency the conditional characteristic
   function of the area given the radial endpoint has the continuous,
   strictly positive version in §4.3. The [regular conditional law](FlagAreas/Manuscript/Kernel.lean)
   is uniquely determined by weak continuity on the interior. Conditioning
   on shrinking balls converges to it at every interior endpoint.
5. The joint law of this vector divided by time converges to the product
   of independent centered Cauchy laws of scale $n-1$.

Here $Y_j$ is the squared modulus of the chosen pivot entry in column $j$.
The construction realizes the horizontal matrix Itô equation, the affine
equation and the radial and angular equations on one probability space.

## Where to start

All theorem names below are in the `FlagAreas` namespace. The
[guide to results](docs/RESULTS.md) groups the supporting lemmas by topic.

| Paper | Lean entry point | Scope |
| --- | --- | --- |
| §2.1 | [Normal.exists_unique](FlagAreas/Normal/Unique.lean) | Weak Laplacian for the normal metric with normalized quotient Haar volume |
| §2.1 | [Projective.global_lagrangian](FlagAreas/Projective/Global.lean) | Lagrangian tangent spaces in the product of projective spaces |
| §2.2 | [Koornwinder.jacobi_expansion](FlagAreas/Koornwinder/Expansion.lean) | Spectral expansion on the closed simplex for the parameters used in the transforms |
| §2.2 | [SimplexJacobi.transition_series](FlagAreas/SimplexJacobi/Expansion.lean) | All positive Dirichlet shapes, with the [self-adjoint generator](FlagAreas/SimplexJacobi/Infinitesimal.lean) and [continuous Jacobi process](FlagAreas/JacobiProcess/Problem.lean) |
| §3 | [Normal.exists_start](FlagAreas/Normal/Start.lean) | Global flag diffusion from an arbitrary initial probability law |
| §3 | [Variation.flag](FlagAreas/Variation/Flag.lean) | Three complex quadratic covariations as limits of affine increment sums |
| §3.3 | [JacobiProcess.flag_sphere](FlagAreas/JacobiProcess/Compare.lean) | Equality of radial path laws when initial masses agree in distribution |
| §§3–4 | [Immersion.realize](FlagAreas/Immersion/System.lean) | Horizontal reconstruction on the original filtration for a random start in the chart |
| §4.1 | [Transport.exists_lift](FlagAreas/Transport/Main.lean) | Unique global horizontal transport from any compatible frame known at time zero |
| §4.1 | [Transport.split](FlagAreas/Transport/Split.lean) | Pathwise unitary factorization with independent horizontal and vertical components |
| §4.2 | [Transport.criterion](FlagAreas/Transport/Criterion.lean) | Characterization of horizontal Brownian frames by projection and connection sums |
| §4.2 | [Projective.area_increment](FlagAreas/Projective/Sum.lean) | Sum of the stochastic areas as a lifted determinant phase |
| §4.2 | [Polar.coupled](FlagAreas/Polar/Flag.lean) | Affine and area equations driven by the same Brownian family, with [mixed covariations](FlagAreas/Variation/Cross.lean) |
| §4.2 | [Variation.flag_polar](FlagAreas/Variation/Polar.lean) | Mass and stochastic area brackets on arbitrary vanishing meshes |
| §4.2 | [Variation.flag_joint](FlagAreas/Variation/Joint.lean) | Lebesgue null sets of area increments jointly with radial observations |
| §4.2 | [StrongRadial.horizontal](FlagAreas/StrongRadial/Main.lean) | Strong radial solution for prescribed Brownian drivers and random interior masses |
| §4.2 | [StrongRadial.flag_independent](FlagAreas/StrongRadial/Independence.lean) | Independence of radial history and angular Brownian drivers |
| §§4–5 | [Gaussian.flag_whole and sphere_whole](FlagAreas/Gaussian/Whole.lean) | Gaussian increments conditional on the entire radial path, including future masses |
| §§4.2–4.4 | [StrongAngle.horizontal](FlagAreas/StrongAngle/Main.lean) | Prescribed-driver mass and angle system with [Gaussian increments](FlagAreas/StrongAngle/Condition.lean), [endpoint transform](FlagAreas/StrongAngle/Endpoint.lean) and [Cauchy limit](FlagAreas/StrongAngle/Flag.lean) |
| §4.3 | [TwoPoint.past](FlagAreas/TwoPoint/Past.lean) | Area increment transform given the past and final radial weights |
| §4.4 | [Mixture.delayed_area](FlagAreas/Mixture/Area.lean) | Joint Cauchy limit from any initial law after any positive delay |
| §§4.4–5 | [Scaling.flag and Scaling.sphere](FlagAreas/Scaling/Flag.lean) | Independent Cauchy limits for increments on every finite grid |
| §5 | [SkewProduct.representation](FlagAreas/SkewProduct/Representation.lean) | Winding identities for matching positive initial masses |
| §5 | [Manuscript.WithArea.unequal_speeds](FlagAreas/Manuscript/Speeds.lean) | Strong Markov diffusion on the sphere with a separate real speed in each angle, and its generator |
| §5 | [BergerMetric.transition](FlagAreas/BergerMetric/Strong.lean) | Intrinsic Berger heat kernel at stopping times for nonzero speeds |
| §5 | [Planar.limits](FlagAreas/Planar/Joint.lean) | Joint Euclidean limits with inverse-square clock and logarithmic scaling |
| §5 | [Yor.formula](FlagAreas/Yor/Atoms.lean) | Conditional probabilities for angle lifts under general polar densities |
| §5 | [Return.sphere](FlagAreas/Return/Weak.lean) | Weak convergence to the pinned loop in the uniform topology on the full time interval |
| §5 | [Doob.sphere](FlagAreas/Doob/Main.lean) | Pinned Berger loops, bridge law and winding probabilities |

## Scope and conventions

* Coordinates use `Fin n` and time is real and nonnegative. The pivot row
  is arbitrary. A flag can start outside a chart. The
  [entrance theorem](FlagAreas/Normal/Entrance.lean) puts it in every pivot
  chart simultaneously for all strictly positive times almost surely.
* The global flag martingale problem uses smooth tests lifted to unitary
  frames. The geometry is expressed through projectors, horizontal lifts
  and integration by parts. The [real analytic atlas](FlagAreas/Atlas/Manifold.lean)
  gives nested flags a mathlib manifold structure in the quotient topology.
  [Atlas.problem_iff](FlagAreas/Atlas/Tests.lean) gives the equivalent
  intrinsic $C^2$ martingale problem.
  The [smooth normal metric](FlagAreas/Riemann/Metric.lean) is obtained from
  derivatives of the line projectors. Its [normalized Hausdorff volume](FlagAreas/Riemann/Normalized.lean)
  equals the pushforward of unitary Haar probability. The frame projection is a
  [Riemannian submersion](FlagAreas/Unitary/Submersion.lean) for the
  [bi-invariant trace metric](FlagAreas/Unitary/Invariant.lean), with
  [totally geodesic fibers](FlagAreas/Unitary/Fiber.lean) and a
  [geodesic trace formula](FlagAreas/Unitary/Laplacian.lean). Use the scopes `FlagAreas.Normal`,
  `FlagAreas.Atlas`, `FlagAreas.Riemann`, `Matrix.Norms.Operator` and `Bundle` together.
* The [Jacobi series](FlagAreas/SimplexJacobi/Expansion.lean) converges absolutely
  for every $\kappa_j>-1/2$ at positive times. Its sum is
  [strictly positive](FlagAreas/SimplexJacobi/Positive.lean) on the closed simplex.
  The [eigenfunction equation](FlagAreas/SimplexJacobi/Eigen.lean) holds on the boundary too.
  The [real spectrum](FlagAreas/SimplexJacobi/Resolvent.lean) and [infinitesimal generator](FlagAreas/SimplexJacobi/Infinitesimal.lean)
  use the [complete Hilbert basis](FlagAreas/SimplexJacobi/Hilbert.lean). See also the
  [Dirichlet density](FlagAreas/Reduced/Density.lean) and [independent-coordinate formulas](FlagAreas/Reduced/Heat.lean).
  The [continuous Jacobi process](FlagAreas/JacobiProcess/Motion.lean) starts anywhere in the closed simplex.
  Its [polynomial martingale problem](FlagAreas/JacobiProcess/Problem.lean) determines the
  [path law](FlagAreas/JacobiProcess/Law.lean) and the [transition law at stopping times](FlagAreas/JacobiProcess/Strong.lean).
* [Intrinsic unitary Brownian motion](FlagAreas/Unitary/Problem.lean)
  projects onto both flags and the [Berger sphere](FlagAreas/BergerMetric/Start.lean)
  at speed $\sqrt{2}$. The [intrinsic heat kernel](FlagAreas/BergerMetric/Strong.lean)
  uses [normalized Hausdorff volume](FlagAreas/BergerMetric/Normalized.lean).
* The [global Berger heat density](FlagAreas/GlobalHeat/Law.lean) assumes
  nonzero speed and $n\ge2$. The [strong Markov theorem](FlagAreas/Spherical/Strong.lean)
  also covers zero speed. The [planar winding integral](FlagAreas/Planar/Main.lean)
  and [scalar Spitzer theorem](FlagAreas/Lamperti/Spitzer.lean) allow $n=1$.

## Build and check

Install [elan](https://github.com/leanprover/elan) and Python 3. Lean and mathlib are pinned to v4.37.1.
From this directory run

```sh
./verify.sh
```

The script builds the project, checks [examples](Tests.lean), prints the
[manuscript statements](Manuscript.lean) and runs the [named audit](Audit.lean).
[The correspondence check](checks/manuscript.py) verifies the TeX digest,
the order of the numbered statements, the links to the Lean declarations,
their printed types and their presence in the named audit. It also checks
the order, printed types and audit entries of the [supporting results](checks/Appendix.lean).
Lean checks all 38 names against its theorem declarations and resolves the source
locations used for the links. After reviewing a change, refresh the corresponding
sheet with the appropriate command.

```sh
lake env lean Manuscript.lean | python3 checks/manuscript.py --write
lake env lean checks/Appendix.lean | python3 checks/manuscript.py --appendix --write
```

The cache command fetches only the modules used here and their dependencies.
Use `lake exe cache get` for the whole library.

After `lake build`, you can also run the two full checks individually from the
repository root.

```sh
lake env lean checks/FullInventory.lean
lake env lean --run checks/ReplayFlag.lean
```

The [inventory](checks/FullInventory.lean) fails if any project declaration
depends on axioms outside `propext`, `Classical.choice` and `Quot.sound`, or if
a source under `FlagAreas/` is absent from the root import. The [replay
check](checks/ReplayFlag.lean) loads only external dependencies into a second
environment and rechecks the project with Lean's kernel. It lists unsafe or
partial declarations excluded by replay. These checks do not establish that
a Lean statement expresses the intended mathematics. The separate script
[formulas.py](checks/formulas.py) compares the displayed generators and the
transform of §4.3 with direct numerical computations. See the [review
checklist](docs/REMAINING.md) for that comparison.

## Citation

To cite the formalization, use [CITATION.cff](CITATION.cff) and include the
commit you used. For the mathematical results, please also cite the paper,
[arXiv:2504.09124](https://arxiv.org/abs/2504.09124).

## AI disclosure

The Lean formalization was carried out by Astra 6.3 and Claude Opus 5.6 agents
under the supervision of Fabrice Baudoin.
The comparison of the Lean statements with the manuscript in the
[review record](docs/REVIEW.md) was also made by Claude Opus 5.6.

## License

The Lean formalization and supporting scripts are licensed under the
[Apache License, Version 2.0](LICENSE). The [manuscript](paper/flag-manifolds.tex)
is excluded from this software license.
