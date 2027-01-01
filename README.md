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

**Milestones 1 and 2 are complete.** The main result so far is
[`tendsto_limitLaw_of_boundary`](FlagAreas/Boundary.lean). It gives weak convergence
to the independent product of Cauchy laws for a measurable rescaled process
and associated radial coordinates in $[0,1]$ under two substantive assumptions.

1. The weighted expectation satisfies the integrated identity from §4.4.
2. For every $\varepsilon>0$, there is a $\delta>0$ such that at all sufficiently
   large times the probability that any radial coordinate is below $\delta$
   is less than $\varepsilon$.

The next goal is to prove both assumptions from the joint generator.
The construction of flag Brownian motion remains open.

| File | Result | Remaining input |
| --- | --- | --- |
| [Jacobi](FlagAreas/Jacobi.lean) | The singular terms cancel after substituting derivatives of the power product. | Justify the derivatives and apply the generator. |
| [Weight](FlagAreas/Weight.lean) | Dropping a terminal weight from a unit phase costs at most the expected weight deficit. | Applied in the boundary theorem. |
| [Transform](FlagAreas/Transform.lean) | The explicit weighted expression converges. The area transform has the same limit given a vanishing error bound. The winding correction preserves this limit. | Derive the weighted identity and the winding relation from the processes. |
| [WeakLimit](FlagAreas/WeakLimit.lean) | A continuous-time Lévy reduction and a product characteristic function calculation. | Apply to the specific laws. |
| [Cauchy](FlagAreas/Cauchy.lean) | The centered Cauchy characteristic function at all nonnegative scales, by Fourier inversion. | Complete. |
| [LimitLaw](FlagAreas/LimitLaw.lean) | Identifies the independent product law and specializes weak convergence to it for $n\ge 2$. | Applied in the boundary theorem. |
| [Boundary](FlagAreas/Boundary.lean) | Derives the error estimate and weak convergence from the two assumptions above. | Prove both assumptions for the radial and area processes. |

## Build and check

Install [elan](https://github.com/leanprover/elan). Lean and mathlib are pinned to v4.37.1.
From this directory run

```sh
./verify.sh
```

The script builds the project, checks [examples](Tests.lean) and runs the audit. Its cache command fetches only the modules used here and their dependencies.
Use `lake exe cache get` for the whole library. Check that the audit lists only
`propext`, `Classical.choice` and `Quot.sound`. Add new public milestones to the audit.
