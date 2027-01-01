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

[`area_limit_of_equations`](FlagAreas/WeightedIdentity.lean) proves weak
convergence of the law of $A(t)/t$ to the product Cauchy law. It assumes
measurable time slices, a deterministic start $(x,0)$ and radial coordinates
in $(0,1]$ almost surely at each time. The two process assumptions are
differential forms of Dynkin's expectation identity.

1. For the joint generator, test against
   $F_v(y,a)=e^{i\langle v,a\rangle}\prod_j y_j^{|v_j|/2}$ at every fixed frequency,
   including the right derivative in time at zero.
2. For each radial coordinate, test against $(1-y)^k$ at positive times.

The eigenfunction calculation gives the weighted identity from the first
assumption. The second yields the moment recurrence and controls probability
near the simplex faces. Applying this result to flag Brownian motion still
requires its construction and justification of both expectation equations.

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
| [WeightedIdentity](FlagAreas/WeightedIdentity.lean) | Derives the integrated formula and area limit. | Establish both expectation equations for flag Brownian motion. |

## Build and check

Install [elan](https://github.com/leanprover/elan). Lean and mathlib are pinned to v4.37.1.
From this directory run

```sh
./verify.sh
```

The script builds the project, checks [examples](Tests.lean) and runs the audit. Its cache command fetches only the modules used here and their dependencies.
Use `lake exe cache get` for the whole library. Check that the audit lists only
`propext`, `Classical.choice` and `Quot.sound`. Add new public milestones to the audit.
