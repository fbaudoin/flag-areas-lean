# Brownian motion and stochastic areas on complex full flag manifolds

Lean 4 project for the paper by Fabrice Baudoin, Nizar Demni, Teije Kuijper and Jing Wang.
References follow the revised manuscript EJP2504-019.

**First goal.** For a flag Brownian motion started in the affine chart, show that the
joint law of the stochastic areas divided by time converges to the product of
$n$ centered Cauchy laws of scale $n-1$, for $n\ge 2$. At frequency $u$ the predicted limit is

$$
\lim_{t\to\infty}\mathbb E\exp\left(i\langle u,\theta(t)\rangle/t\right)
=\exp\left(-(n-1)\sum_{j=1}^n |u_j|\right).
$$

[Proof plan and paper references](docs/PLAN.md) · [Lean entry point](FlagAreas.lean) · [Axiom check](Audit.lean)

## What Lean proves so far

[`area_limit_of_closed_paths`](FlagAreas/NonExit.lean) gives weak
convergence of the laws of $A(t)/t$ for continuous processes $(Y,A)$ with
measurable time slices and a deterministic start $(x,0)$ with $x_j>0$.
Almost surely, the radial coordinates must stay in $[0,1]$ for all nonnegative times.
The process must solve the localized martingale problem for the joint
generator in §4.2 on twice continuously differentiable complex functions
of the positive radial and unrestricted angular coordinates.

Lean proves that the radial coordinates almost surely never hit zero.
It verifies the smoothness of the Fourier modes, derives the radial
generator by restriction to one coordinate, removes localization and
proves the differential expectation equations, weighted identity and
large-time boundary estimate. The construction of the flag process
and the proof that it satisfies these hypotheses remain open.

**From unitary frames.** [`MatrixProblem.nonexit`](FlagAreas/MatrixProblem.lean)
proves that a continuous frame satisfying the horizontal or full matrix
martingale problem stays in the chart almost surely from an interior start.
This uses global smooth tests and requires no lifted angles.

[`horizontal_squares` and `unitary_squares`](FlagAreas/SquaresProblem.lean)
compute the joint generators by twice differentiating along $U\exp(tH)$
with local angle increments $\mathrm{Im}\log(z(t)/z(0))$.
[`squares_limit`](FlagAreas/SquaresProblem.lean) deduces the Cauchy limit
for the lifted sum-of-squares martingale problem. [LiftProcess.lean](FlagAreas/LiftProcess.lean)
constructs the continuous adapted angle increments from the entries of
an adapted frame and proves their phase identity. Transferring martingale
tests to that lift and constructing the Brownian frame remain open.

**Passing between charts.** [`chart_dynkin`](FlagAreas/Patching/Glue.lean)
proves the differential expectation identity for a bounded test that
agrees locally, including its drift, with global martingale tests. The
state selecting each chart must be continuous and adapted.

**Pairwise drivers.** [`area_limit_of_edges`](FlagAreas/EdgeProblem.lean)
starts from the Itô martingale problem for the two real noises on each
unordered pair and assumes unit radial mass. Lean computes the covariance
blocks, proves non-exit using only radial tests, and then identifies the
joint generator. Deriving these tests from stochastic integrals remains open.

**Winding extension.** [`angular_limit`](FlagAreas/Winding.lean) allows
arbitrary deterministic starting angles and a fixed matrix of corrections
to the angular second derivatives. [`winding_limit`](FlagAreas/Winding.lean)
specializes this theorem to the Berger coefficients, including the round
case. It assumes that the angular and radial processes solve the indicated
martingale problem. Identifying that problem with sphere Brownian motion
is still required.

**Flag geometry.** [Flags.lean](FlagAreas/Geometry/Flags.lean) identifies
nested full flags with unitary frames modulo diagonal phases as sets.
[Torus.lean](FlagAreas/Geometry/Torus.lean) gives a homeomorphism of the open
frame chart with its affine image times the torus. [Metric.lean](FlagAreas/Geometry/Metric.lean)
proves orthonormality and expansion for the trace metric, its invariance
under conjugation, the column norm and horizontality identities, and
the algebraic Itô correction $-nU$. Smooth quotient geometry and the
stochastic differential equation still require further work.

| File | Result | Remaining input |
| --- | --- | --- |
| [Jacobi](FlagAreas/Jacobi.lean) | The singular terms cancel after substituting derivatives of the power product. | Applied in the joint generator calculation. |
| [Weight](FlagAreas/Weight.lean) | Dropping a terminal weight from a unit phase costs at most the expected weight deficit. | Applied in the boundary theorem. |
| [Transform](FlagAreas/Transform.lean) | The explicit weighted expression converges. The area transform has the same limit given a vanishing error bound. The winding correction preserves this limit. | Establish the winding relation. |
| [WeakLimit](FlagAreas/WeakLimit.lean) | A continuous-time Lévy reduction and a product characteristic function calculation. | Apply to the specific laws. |
| [Cauchy](FlagAreas/Cauchy.lean) | The centered Cauchy characteristic function at all nonnegative scales, by Fourier inversion. | Complete. |
| [LimitLaw](FlagAreas/LimitLaw.lean) | Identifies the independent product law and specializes weak convergence to it for $n\ge 2$. | Applied in the boundary theorem. |
| [Boundary](FlagAreas/Boundary.lean) | Derives the error estimate and weak convergence from the weighted identity and boundary control. | Supply boundary control using radial moments. |
| [Moments](FlagAreas/Moments.lean) | Derives boundary control from the radial generator equations and applies it to weak convergence. | Apply the weighted identity. |
| [Eigenfunction](FlagAreas/Eigenfunction.lean) | Computes the joint generator on the Fourier modes. | Complete. |
| [WeightedIdentity](FlagAreas/WeightedIdentity.lean) | Derives the integrated formula and area limit. | Applied to the martingale tests. |
| [Localization](FlagAreas/Localization.lean) | Removes stopping times and proves the differential Dynkin identity. | Requires bounded tests with continuous drift paths. |
| [MartingaleLimit](FlagAreas/MartingaleLimit.lean) | Verifies the bounds and deduces the area limit. | Derived from the joint problem. |
| [JointProblem](FlagAreas/JointProblem.lean) | Obtains both test families from one martingale problem. | Used for the interior limit. |
| [Maximal](FlagAreas/Maximal.lean) | Proves a maximal inequality for localized martingale tests on a finite horizon. | Applied to a logarithmic barrier. |
| [NonExit](FlagAreas/NonExit.lean) | Rules out boundary hits and gives the limit from closed-box paths. | Establish the joint problem for the constructed process. |
| [Angular](FlagAreas/Angular.lean) | Computes the perturbed eigenvalue and the Berger correction. | Complete. |
| [Winding](FlagAreas/Winding.lean) | Transfers the Cauchy limit to the angular generator family. | Derive the generator for geometric windings. |

## Build and check

Install [elan](https://github.com/leanprover/elan). Lean and mathlib are pinned to v4.37.1.
From this directory run

```sh
./verify.sh
```

The script builds the project, checks [examples](Tests.lean) and runs the audit. Its cache command fetches only the modules used here and their dependencies.
Use `lake exe cache get` for the whole library. Check that the audit lists only
`propext`, `Classical.choice` and `Quot.sound`. Add new public milestones to the audit.
