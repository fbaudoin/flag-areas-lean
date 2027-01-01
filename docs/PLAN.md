# Formalization plan

The first release should prove the joint area limit in §4.4 for an explicit
class of radial and angular processes. The next release should show that the
Brownian motion constructed in §§2–4 belongs to that class. Keep the two
theorem statements distinct until the construction is complete.

Use $n\ge2$, real time, $u\in\mathbb R^n$ and $x_j=\lambda_j(0)>0$ with
$\sum_j x_j=1$. Index coordinates by `Fin n` and use `State n` for the
Euclidean space on which mathlib takes characteristic functions. A point on
the closed simplex is suitable for weak convergence. Use the relative
interior for logarithms, inverse powers and the affine chart.

## 1. Identify the target law

**First pull request.** Prove the scalar characteristic function of
`ProbabilityTheory.cauchyMeasure 0 γ` for positive scale. Check the scaling
and Fourier convention against the pinned mathlib source. A possible proof
starts with the Fourier transform of $e^{-\gamma |v|}$, splits at zero,
integrates two exponentials, and uses Fourier inversion. Account for the
$2\pi$ in the Fourier transform convention when switching to `charFun`.

Take $\gamma=n-1$ and use `product_charFun` to identify the pushforward of
the product measure under `WithLp.toLp 2`. Package it as a probability
measure. The deliverable is `weakLimit_of_weighted` specialized to the
concrete product Cauchy law with no `identify` hypothesis. Test $n=2$,
$u=0$ and frequencies supported on one coordinate.

## 2. Remove the terminal weight (§4.4, `limit stochastic area`)

Let $w_t(y)=\prod_j y_j^{|u_j|/(2t)}$ and $Z_t=e^{i\langle u,\theta(t)\rangle/t}$.
The starting point is the integrated identity

$$
\mathbb E[w_t(\lambda(t)) Z_t]
= e^{-(n-1)\sum_j|u_j| - \frac{1}{2t}\sum_{j\ne k}(u_j u_k+|u_j u_k|)}
  w_t(x).
$$

The right side is `weightedRhs`. Use `weight_error` to bound the difference
from the ordinary characteristic function by $\mathbb E[1-w_t(\lambda(t))]$.
Prove a lemma with two parameters. On $\min_j y_j\ge\delta>0$ the weight is
at least $\delta^{\sum_j |u_j|/(2t)}$. On the complement bound the deficit by
one. First choose $\delta$ to control the boundary probability, then send
$t$ to infinity. Pointwise convergence alone would miss the moving law.

**Exit test.** Obtain convergence to the product Cauchy law from the integrated
identity and a boundary probability bound, with no abstract error hypothesis.
Use `weakLimit_of_weighted`, which already reduces real time to arbitrary
sequences via mathlib's Lévy convergence theorem.

## 3. Prove the two inputs from the joint generator

Start from the joint generator in §4.2 (`skew product`) as a martingale
problem. Record continuity, interior non-exit and the allowed stopped test
functions explicitly. The following proposed route bypasses the spectral
expansion for the limit theorem. It needs a proof in Lean.

* **Boundary bound.** For a coordinate $j$ set $m_k(t)=\mathbb E[(1-\lambda_j(t))^k]$.
  Applying the radial generator $2\widehat{\mathcal G}$ in §3.3 (`Th1`) gives
  $m_0=1$ and, for $k\ge1$,

  $$
  m_k'=2k[(n+k-2)m_{k-1}-(n+k-1)m_k].
  $$

  Induct on $k$ using the stable linear ODE to get
  $m_k\to(n-1)/(n+k-1)$. Bound $\Pr(\lambda_j(t)\le\delta)$ by
  $m_k(t)/(1-\delta)^k$. Choose $k$ large before taking $\delta$ small
  and use a finite union bound. The paper's alternative is convergence
  to the uniform simplex law via the Jacobi kernel.
* **Weighted identity.** At fixed frequency $v$, differentiate
  $F_v(y,a)=e^{i\langle v,a\rangle}\prod_j y_j^{|v_j|/2}$ in the interior.
  Combine `jacobi_cancellation` with the angular second derivatives.
  The eigenvalue should be
  $-(n-1)\sum_j|v_j|-\tfrac12\sum_{j\ne k}(|v_jv_k|+v_jv_k)$.
  Test the real and imaginary parts, stop away from the boundary and
  remove the stops using boundedness on finite horizons. Only then set
  $v=u/t$ at the chosen terminal time. Check both $v=(1,1)$ and
  $v=(1,-1)$ in dimension two to catch a sign or pair-counting error.

**Exit test.** Prove the area limit for solutions of this martingale problem.
Neither the integrated transform nor radial convergence should remain as a premise.

## 4. Construct the process (§§2.1, 3 and 4.1–4.2)

Audit the available stochastic calculus before choosing dependencies. Budget
separate work for matrix Itô calculus, stochastic integration, horizontal
lifts and non-exit. Mathlib's Brownian motion files alone do not establish
these steps for a manifold.

1. Model column phases by the diagonal torus acting on $U(n)$. Relate the
   quotient to flags and prove that the squared moduli of the last row sum
   to one. In the chart prove $\lambda_j=(1+\|w_j\|^2)^{-1}$.
2. With the paper's trace normalization construct the unitary diffusion
   and its projection. Verify the chart SDE and quadratic variations
   (`lemma:expression_wt`, `lemma-qv-dw`, `Laplacian full flag`).
   Prove almost sure nonvanishing from an interior start.
3. Define areas with the manuscript's sign (`def-theta`). Prove the
   horizontal lift and joint generator (`skew product unitary`,
   `horizontal Laplace`). Check the vanishing mixed radial-angular terms
   and the positive off-diagonal angular covariance rate of one.

**Exit test.** Apply step 3 to the constructed process with only the
paper's starting hypotheses. This is the first full area theorem.

## 5. Recover the exact conditional law (§§2.2, 4.2–4.3)

This branch can proceed in parallel with step 4. Prove conditional
Gaussianity given the radial path, justifying the independent driving noise.
Establish the bounded density martingale and the drift shift
$\kappa_j=1/2+|u_j|$ under change of measure. Develop the Jacobi transition
kernel and its Dirichlet reference measure. Prove the integrated identity
against bounded endpoint tests before taking a density ratio. Check the
time $2t$, both reference densities and the ordered cross terms.
Prove positivity and continuity for the claimed interior version of the
conditional transform (`carac area flag`). An almost-everywhere statement
alone cannot justify evaluation at a fixed endpoint.

## 6. Transfer to windings (§5)

Prove the last-row projection at Berger parameter $\sqrt2$ and the
independent common rotation (`Representation BM sphere`, `common-rotation`).
Derive `winding-transform`, integrate out the endpoint and specialize to
$u/t$. Use `winding_tendsto` for increments, remove the fixed initial phase
and conclude `limit simul wind` for every $\mu>0$, including the round
sphere. Track the Euclidean time change and the loop winding formula as
separate extensions. The bridge formula needs a fixed-endpoint lift argument.

## Review standard

Every milestone should build via `./verify.sh`, add its main declaration to
`Audit.lean`, and list any remaining mathematical hypotheses in the README.
Track the distinction between an operator identity, a theorem about solutions
of a martingale problem, and a theorem about the constructed Brownian motion.
Use no placeholders or new axioms to bridge these steps.
