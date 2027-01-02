# Formalization plan

[Theorem guide](RESULTS.md) · [Project overview](../README.md)

For the revised manuscript, start with the [single Lean import](../FlagAreas/Manuscript.lean),
[13 numbered statements](STATEMENTS.md), [supporting statements](SUPPLEMENT.md)
and [comparison notes](REMAINING.md).

The proof of the joint area limit combines a generator calculation, a
boundary estimate and a construction of the flag process. Sections 1–6
trace these arguments in dependency order. Later sections develop the
intrinsic martingale problem, reconstruction, conditional laws, heat kernels
and loops. For an entry point with all assumptions visible, see
[`polar_flag_sde`](../FlagAreas/PolarArea.lean) for a prescribed flag and
[`Immersion.realize_after`](../FlagAreas/Immersion/System.lean) for a
diffusion with arbitrary initial distribution.

Use $n\ge2$, real time, $u\in\mathbb R^n$ and $x_j=\lambda_j(0)>0$ with
$\sum_j x_j=1$. Index coordinates by `Fin n` and use `State n` for the
Euclidean space on which mathlib takes characteristic functions. A point on
the closed simplex is suitable for weak convergence. Use the relative
interior for logarithms, inverse powers and the affine chart.

## 1. Identify the target law

**Complete.** [Cauchy.lean](../FlagAreas/Cauchy.lean) proves
`charFun_cauchy_zero` at every nonnegative scale. For $\gamma>0$ the Fourier
transform of $e^{-2\pi\gamma|t|}$ is the centered Cauchy density. Integrate
over each half-line and invert at $s/(2\pi)$ to obtain $e^{-\gamma|s|}$.
At zero scale the law is the point mass at zero.

[LimitLaw.lean](../FlagAreas/LimitLaw.lean) defines `limitLaw` by transporting
the product of the scalar laws at scale $n-1$ to Euclidean space.
`charFun_limitLaw` and `tendsto_limitLaw_of_weighted` discharge the target
identification in the general Lévy reduction. [Tests.lean](../Tests.lean)
checks zero frequency, a coordinate axis at $n=2$ and both signs in the
ordered cross term.

## 2. Remove the terminal weight (§4.4, `limit stochastic area`)

Let $w_t(y)=\prod_j y_j^{|u_j|/(2t)}$ and $Z_t=e^{i\langle u,\theta(t)\rangle/t}$.
The starting point is the integrated identity

$$
\mathbb E[w_t(\lambda(t)) Z_t]
= e^{-(n-1)\sum_j|u_j| - \frac{1}{2t}\sum_{j\ne k}(u_j u_k+|u_j u_k|)}
  w_t(x).
$$

**Complete.** The right side is `weightedRhs`. In
[Boundary.lean](../FlagAreas/Boundary.lean), `weight_error` bounds the difference
from the ordinary characteristic function by $\mathbb E[1-w_t(\lambda(t))]$.
On $\min_j y_j\ge\delta>0$ the weight is at least $w_t((\delta,\ldots,\delta))$.
On the complement the deficit is at most one. The proof of `deficit_tendsto`
uses `AvoidsBoundary` to choose $\delta$ first, then sends $t$ to infinity.
This order handles the changing law of the endpoint.

The theorem `tendsto_limitLaw_of_boundary` applies this bound to the identity
above and proves weak convergence to the product Cauchy law. Its input $X(t)$
is already rescaled by time. No independence between $X$ and the radial
process $Y$ is assumed.

## 3. Prove the two inputs from the joint generator

Start from the joint generator in §4.2 (`skew product`) as a martingale
problem. Record continuity, interior non-exit and the allowed stopped test
functions explicitly. The following route bypasses the spectral
expansion for the limit theorem. Both implications are proved under differential expectation equations.

* **Boundary bound.** [Moments.lean](../FlagAreas/Moments.lean) proves this step assuming the differential expectation identity on powers. For a coordinate $j$ set $m_k(t)=\mathbb E[(1-\lambda_j(t))^k]$.
  Applying the radial generator $2\widehat{\mathcal G}$ in §3.3 (`Th1`) gives
  $m_0=1$ and, for $k\ge1$,

  $$
  m_k'=2k[(n+k-2)m_{k-1}-(n+k-1)m_k].
  $$

  Induct on $k$ using the stable linear ODE to get
  $m_k\to(n-1)/(n+k-1)$. Bound $\Pr(\lambda_j(t)\le\delta)$ by
  $m_k(t)/(1-\delta)^k$. Choose $k$ large before taking $\delta$ small
  and use a finite union bound. The Lean proof chooses the strip so that $(1-\delta)^k>1/2$. The paper's alternative is convergence
  to the uniform simplex law via the Jacobi kernel.
* **Weighted identity.** [Eigenfunction.lean](../FlagAreas/Eigenfunction.lean)
  differentiates the logarithmic representation of $F_v$ on the positive
  orthant. The diagonal and ordered mixed terms give the eigenvalue
  $-(n-1)\sum_j|v_j|-\tfrac12\sum_{j\ne k}(|v_jv_k|+v_jv_k)$.
  [WeightedIdentity.lean](../FlagAreas/WeightedIdentity.lean) solves the
  expectation equation with an integrating factor and then takes $v=u/t$.
  The two sign tests in dimension two give rates four and two.

**Localization complete for the two test families.**
[Localization.lean](../FlagAreas/Localization.lean) uses stopped martingales
in mathlib with time index $\mathbb R_{\ge0}$. For a test observable $F$
and drift $G$, assume that $F_t-\int_0^t G_s\,ds$ stopped at each member
of a sequence of random times tending almost surely to infinity agrees
with a martingale at all times outside a null set. This formulation allows
changes on exceptional paths without assuming completeness of the filtration.
`LocalTest.of_stopped` handles exact equality.
On $[0,T]$ the stopped processes are bounded by $C(1+T)$ when both functions
are bounded by $C$. Dominated convergence gives the expectation identity.
Continuity of drift paths permits differentiation under the integral,
including a right derivative at zero. The proof only needs the stopped
martingale property, so it does not require the times to be certified
separately as stopping times.

[MartingaleLimit.lean](../FlagAreas/MartingaleLimit.lean) verifies boundedness
and continuity for radial powers and joint modes, using the eigenfunction
calculation to control the singular terms together. The theorem
`area_limit_of_martingales` assumes pathwise non-exit and these martingale tests.
[JointProblem.lean](../FlagAreas/JointProblem.lean) derives both families
from a single martingale problem for interior C² functions. It computes
the generator on one-coordinate tests and projects the resulting complex
martingale to its real part by commutation with conditional expectation.
Theorem `area_limit_of_joint_problem` uses non-exit.

**Non-exit from a closed box.** [NonExit.lean](../FlagAreas/NonExit.lean)
proves that the regularized barriers $b_\delta(y)=-\log(\delta+y)$ suffice to
establish non-exit of a continuous coordinate started at $x>0$. For $d=n-1$,

$$
L b_\delta(y)=2\left(\frac{dy}{\delta+y}
-\frac{\delta(1-y)}{(\delta+y)^2}\right)\le 2d.
$$

On a horizon $T$, add $1+2dT$ to the compensated barrier to dominate the
positive part of the barrier. [Maximal.lean](../FlagAreas/Maximal.lean)
bounds crossing probabilities, first on finite time sets and then on
countable dense sets by continuity. Set $\delta=e^{-r-1}$. A visit to zero
forces a crossing of level $r$, with probability bounded by
$(1+2dT-\log x)/r$. Let $r$ grow and take integer horizons.
Theorem `area_limit_of_closed_paths` applies this result to each coordinate.
The proof of non-exit itself uses only the regularized one-coordinate tests.
The joint martingale hypothesis at this step is supplied by
[`Joint.flag_area`](../FlagAreas/Joint/Tests.lean).

## 4. Construct the process (§§2.1, 3 and 4.1–4.2)

The construction first gives the matrix martingale problem. The
stochastic integral arguments recover its drivers and identify the
solutions of the corresponding Itô and Stratonovich equations.

1. **Set-level quotient and chart topology complete.**
   [Flags.lean](../FlagAreas/Geometry/Flags.lean) defines the nested spaces
   of a full flag, constructs a frame from unit vectors in successive
   orthogonal differences and identifies the fibers of the flag map.
   [Chart.lean](../FlagAreas/Geometry/Chart.lean) allows any pivot row,
   retaining a row of ones. It proves the simplex and radius identities
   $\lambda_j=(1+\|w_j\|^2)^{-1}$ and $w_j^* w_k=-1$ for $j\ne k$.
   [Section.lean](../FlagAreas/Geometry/Section.lean) normalizes columns
   to give the positive pivot section.
   [Torus.lean](../FlagAreas/Geometry/Torus.lean) recovers the phases
   and proves the chart trivialization is a homeomorphism. The quotient
   equivalence alone makes no smoothness claim.
2. **Trace and tangent calculations complete.**
   [Metric.lean](../FlagAreas/Geometry/Metric.lean) indexes the skew-Hermitian
   directions by ordered pairs. The diagonal is $i\sqrt{2} E_{jj}$.
   `metric_direction` and `expansion` prove orthonormality and spanning.
   `column_isometry`, `horizontal_iff` and `hopf_iff` verify the metric
   and horizontal-space calculations of §2.1 on matrices $UA$.
   `unitary_correction` evaluates the half-sum of $UA_\alpha^2$ as $-nU$.
   [AffineNoise.lean](../FlagAreas/Geometry/AffineNoise.lean) verifies
   the affine drift and all the bracket coefficients of `lemma-qv-dw`.
   [AffineGenerator.lean](../FlagAreas/Geometry/AffineGenerator.lean)
   proves the operator identity in `Laplacian full flag`.
   [Projection.lean](../FlagAreas/Projection.lean) projects both matrix
   problems to the same chart martingale problem on full flags.
   [Driver/Ratios.lean](../FlagAreas/Driver/Ratios.lean) proves the affine
   driving equation in `lemma:expression_wt`. The weak Laplacian is
   characterized in [Normal/Unique.lean](../FlagAreas/Normal/Unique.lean).
3. **Pairwise covariance and operator reduction complete.**
   [Edges.lean](../FlagAreas/Edges.lean) sums over $i<j$. On each pair
   the radial noise has coefficients $\pm2\sqrt{x_ix_j}$ and the angular
   noise has coefficients $\sqrt{x_i/x_j}$ at $j$ and $\sqrt{x_j/x_i}$ at $i$.
   [Characteristics.lean](../FlagAreas/Characteristics.lean) computes the
   covariance blocks and identifies the resulting Itô operator. The radial
   block is $4(\mathrm{diag}(x)-xx^T)$, the mixed block vanishes and the
   off-diagonal angular entries equal one.
   [EdgeProblem.lean](../FlagAreas/EdgeProblem.lean) first uses the radial
   restriction on the closed simplex. Non-exit justifies the subsequent
   use of angular coefficients on the interior.
4. **From matrix directions to the joint generator.**
   [Brackets.lean](../FlagAreas/Geometry/Brackets.lean) contracts the
   trace basis against arbitrary complex-linear functionals. Removing the
   diagonal directions gives the horizontal correction $-(n-1)U$.
   [FrameData.lean](../FlagAreas/Geometry/FrameData.lean) computes the
   complex row drift and both brackets directly from the matrices.
   [Polar.lean](../FlagAreas/Geometry/Polar.lean) expresses the Itô rule for
   $|z_j|^2$ and a local angle in terms of these data.
   [PolarProblem.lean](../FlagAreas/PolarProblem.lean) proves non-exit
   before evaluating angular derivatives.
   [FrameProblem.lean](../FlagAreas/FrameProblem.lean) deduces the limits
   from the two sets of polar martingale tests. The full unitary basis
   adds the identity to the angular second-order coefficients, as expected
   at Berger parameter $\sqrt{2}$.
5. **Lifted sum of squares complete.**
   [Curves.lean](../FlagAreas/Geometry/Curves.lean) proves that $U\exp(tH)$
   stays unitary and computes two derivatives of the masses and local phases.
   [Chain.lean](../FlagAreas/Geometry/Chain.lean) derives the second-order
   chain rule with both mixed derivatives for arbitrary $C^2$ tests.
   [Squares.lean](../FlagAreas/Geometry/Squares.lean) identifies the resulting
   operator with the polar data. Radial tests remain valid on the boundary.
   [MatrixProblem.lean](../FlagAreas/MatrixProblem.lean) proves non-exit
   from the global matrix martingale problem alone.
   [SquaresProblem.lean](../FlagAreas/SquaresProblem.lean) identifies both
   generators and proves the limit under lifted sum-of-squares tests.
6. **Continuous adapted winding increments complete.**
   [Lift.lean](../FlagAreas/Geometry/Lift.lean) sums principal argument
   changes on deterministic meshes. For a nonvanishing continuous path
   every sufficiently fine mesh computes the exact change in a continuous
   logarithm. The limsup formula is measurable even on exceptional paths.
   [LiftProcess.lean](../FlagAreas/LiftProcess.lean) gives adaptedness,
   continuity almost surely and reconstruction of the pivot phases.
7. **Local-to-global expectation identity complete.**
   [Glue.lean](../FlagAreas/Patching/Glue.lean) covers a continuous state
   path by open sets carrying global tests. On a time grid the state at
   the left endpoint selects a martingale increment. Stop taking increments
   after the running sum exceeds the deterministic bound for the centered
   target. For each fixed finite cover the overshoot vanishes with the
   mesh. Every path on a compact interval lies in some finite subcover of
   a countable cover. [Limits.lean](../FlagAreas/Patching/Limits.lean)
   justifies both limits even though the bounds on the individual global
   tests need not be uniform in the number of charts. The result gives
   Dynkin's expectation identity without assuming optional sampling.
8. **Global matrix problem to winding limit complete.**
   [Branches.lean](../FlagAreas/Geometry/Branches.lean) uses smooth cutoffs
   on a local logarithm branch and proves equality of the matrix and
   lifted derivatives there. [LogProcess.lean](../FlagAreas/LogProcess.lean)
   constructs the adapted logarithm state. [MatrixTransfer.lean](../FlagAreas/MatrixTransfer.lean)
   proves the Dynkin equation for each bounded admissible test.
   [MatrixLimit.lean](../FlagAreas/MatrixLimit.lean) establishes weak
   convergence from only the global matrix problem and frame path assumptions.
9. **Area identification complete for horizontal solutions.**
   [Area/Main.lean](../FlagAreas/Area/Main.lean) descends the chart to
   full flags. It constructs a continuous version of the fixed-time
   probability limits of left sums with the sign in `def-theta`.
   [Area/Horizontal.lean](../FlagAreas/Area/Horizontal.lean) proves
   the local cancellation and [Area/Transfer.lean](../FlagAreas/Area/Transfer.lean)
   removes the cutoff. The same proof covers symmetric sums by allowing
   any fixed linear combination of endpoint evaluations with weights
   summing to one. [Mesh.lean](../FlagAreas/Area/Mesh.lean) allows
   arbitrary deterministic partitions with vanishing mesh. The driving noises
   in step 3 are identified by [Polar/Angular.lean](../FlagAreas/Polar/Angular.lean).

10. **Full unitary comparison and fixed-time existence complete.**
    [Unitary.lean](../FlagAreas/Area/Unitary.lean) proves that the
    projected area has the same joint scaled limit as the windings.
    [Comparison.lean](../FlagAreas/Area/Comparison.lean) proves that
    uniform sums of any smooth two-point test vanishing on the diagonal
    are Cauchy in probability under a matrix martingale problem.
    [Existence.lean](../FlagAreas/Area/Existence.lean) removes the cutoff
    and constructs a version measurable at each fixed time.
    [Partitions.lean](../FlagAreas/Area/Partitions.lean) extends this
    identification to all vanishing deterministic meshes and all
    fixed choices of endpoint weights, including symmetric sums. The
    continuous modification follows from equality of projected laws below.

11. **Horizontal reconstruction and joint generator complete.**
    [Lift](../FlagAreas/SkewProduct/Lift.lean) starts the horizontal
    process in the positive-pivot section. The areas recover all phases,
    so the flag and area determine the horizontal lift simultaneously
    in time. [Mixed](../FlagAreas/Joint/Mixed.lean) computes the covariance
    of affine and angular increments. [Generator](../FlagAreas/Joint/Generator.lean)
    contracts it against the real Hessian. [After](../FlagAreas/Patching/After.lean)
    patches increments on arbitrary past events. A past-measurable version
    of the drift integral then gives a local martingale on the original
    filtration. [Tests](../FlagAreas/Joint/Tests.lean) applies this to
    local logarithms and the joint generator.

**Exit test passed.** [flag_area_existence](../FlagAreas/Existence.lean)
constructs the processes and proves the scaled joint limit from dimension,
starting frame in the chart and choice of full or horizontal directions.
[Tests](../Tests.lean) checks a specific rotation without any assumed process.

### Conditional Gaussian calculation (§4.2)

[Product](../FlagAreas/Gaussian/Product.lean) proves that for a continuous
martingale $M$ bounded on each finite time interval and an adapted
continuously differentiable weight $D$ with $|D|\le 1$ and total variation
at most one, $D_t M_t-\int_0^t D'_s M_s\,ds$ is a martingale.
The proof conditions each increment on its past and uses Fubini with
the variation bound. [Integration](../FlagAreas/Gaussian/Integration.lean)
applies this to local tests. The patched test has bounded drift even
when the individual extensions have only bounded compensated processes.

[Potential](../FlagAreas/Gaussian/Potential.lean) identifies the killing
term with half the angular variance rate, nonnegative by the sum of
squares. [Model](../FlagAreas/Gaussian/Model.lean) and
[Evolution](../FlagAreas/Gaussian/Evolution.lean) give the same moment
equations for the Fourier and exponential damping factors on past events.

**Conditional distribution proved.**
[History](../FlagAreas/Gaussian/History.lean) propagates the equations
through ordered finite observation times, using the simplex approximation
theorem to insert a Borel restriction at each observation. A monotone
class argument then covers the generated σ-algebra.
[Remove](../FlagAreas/Gaussian/Remove.lean) cancels the positive endpoint
weight inside conditional expectations. [Fourier](../FlagAreas/Gaussian/Fourier.lean)
integrates the covariance matrix entry by entry. [Law](../FlagAreas/Gaussian/Law.lean)
uses a countable dense set of frequencies and continuity to identify the
regular conditional law, simultaneously for all frequencies at a fixed time.
[`gaussian_flag_area`](../FlagAreas/GaussianArea.lean) combines this
result with the joint generator, endpoint transform and Cauchy limit.

**Conditional increments.** [PastWeight](../FlagAreas/Gaussian/PastWeight.lean)
allows multiplication of the equations by a bounded variable observed at
the start of an interval. [After](../FlagAreas/Gaussian/After.lean) and
[Pass](../FlagAreas/Gaussian/Pass.lean) propagate equality on radial events
from that time onward. [Transfer](../FlagAreas/Gaussian/Transfer.lean) adds
one interval by multiplying through by the earlier damping factor, then
cancelling it after conditioning. [Mesh](../FlagAreas/Gaussian/Mesh.lean)
uses frequency zero to extend the observation horizon.
[Increments](../FlagAreas/Gaussian/Increments.lean) computes the joint
characteristic function. [Independent](../FlagAreas/Gaussian/Independent.lean)
and [JointLaw](../FlagAreas/Gaussian/JointLaw.lean) identify a product of
centered Gaussian laws for each fixed grid, including repeated times.
The exceptional null set may depend on the grid and horizon.
[`gaussian_flag_increments`](../FlagAreas/GaussianArea.lean) gives this
conclusion for the constructed diffusion, and
[`Winding.increments`](../FlagAreas/Winding/Independent.lean) applies to
the Berger model.

## 5. Recover the exact conditional law (§§2.2, 4.2–4.3)

**Checked for monomials.** Write $M_k$ for the expectation of the mode
times $Y^k$ and put $b=\mathrm{rate}(u)+u^T B u$. In
`Endpoint.angular_mixed` and `Endpoint.system_of_matrix`, the diagonal
terms lower one exponent and the ordered pairs combine into the loss

$$
M'_k=2\sum_i k_i(|u_i|+k_i)M_{k-e_i}
-\left(b+2|k|(|k|+n-1+\sum_i|u_i|)\right)M_k.
$$

A zero exponent contributes zero. The bounded generator permits localization
on the whole time interval. After removing the scalar decay,
`Endpoint.System.unique` identifies the result by induction on total degree.
This gives a route to the endpoint identity through the shifted Jacobi
moments without requiring a conditional Gaussian representation.

**Checked for Borel events.** Normalize the weighted mode by its initial
value and multiply by the inverse scalar decay. The resulting moments
have zero imaginary part and nonnegative real part by induction using
integrating factors. For each coordinate, Bernstein approximation uses
the sum of the other coordinates for its complement. Indicators of Borel
events and their complements belong to the cone generated by radial
monomials under positive combinations and bounded pointwise limits.
Thus the normalized transform defines a probability measure by countable
additivity of the integral (`Endpoint.tilted_probability`). This statement
concerns the radial endpoint. The original complex weight need not be real.

**Checked conditional formula.** `Endpoint.JacobiLaw` specifies simplex
support and the full moment recurrence. `Endpoint.JacobiLaw.unique`
identifies these probabilities at each nonnegative time. The normalized
event identity gives the conditional expectation of the tilted mode
as the Radon–Nikodym derivative. Pull the radial weight out of conditional
expectation and cancel it using non-exit. This proves the almost-everywhere
version for the matrix model (`Endpoint.matrix_conditional`).

**Checked reference measures.** `Dirichlet.reference_exists` constructs
a finite measure on the simplex by splitting off one coordinate at a time.
The factor for a split into one coordinate and a tail of length $m$ is
$(1-s)^{m-1}$ against Lebesgue measure on $(0,1)$. The beta integral
evaluates all real monomials with nonnegative exponents. Weighting by
the normalized product of powers with exponents $|u_j|$ gives the Dirichlet
probability of §2.2. The gamma recurrence proves stationarity on the full
monomial family (`Dirichlet.invariant`).

**Checked finite kernels.** For a word of $d$ independent draws with
probabilities $y$, let $k$ count the letters and $D(k)$ be the corresponding
Dirichlet moment. Average $z^k/D(k)$ over the words to obtain a symmetric
nonnegative polynomial kernel of mass one. By `Dirichlet.smooth_limit`,
smoothing a simplex probability recovers every monomial moment as
$d$ tends to infinity. For a shifted Jacobi law, its smoothed density
$F_d$ satisfies the pure-death equations

$$
F'_d=2d(d-1+n+\sum_i|u_i|)(F_{d-1}-F_d),\qquad F_0=1.
$$

See `Dirichlet.approx_deriv` for the reduction from the full hierarchy.

**Checked density theorem.** The time derivatives of these polynomials
satisfy the same equations. Comparison with a finite sum of exponentials
bounds every derivative uniformly in degree at fixed positive time.
Dividing by the quadratic rates and telescoping gives the error
$C(t)/(d+1)$ on the closed simplex. A second comparison supplies a
strictly positive lower bound in the limit. The limit has the correct
moments and hence gives the density relative to the Dirichlet probability.
Multiplying by the reference weight supplies the common-measure density.
`Dirichlet.density_ratio` identifies the Radon–Nikodym derivative with
the quotient of these continuous positive densities on the interior.

**Checked degree expansion (§2.2).** Put $a=n+\sum_j|u_j|$. The finite
multinomial kernels $K_d$ determine symmetric blocks $B_i$ by

$$
K_d(x,y)=\sum_{i=0}^d\left(\prod_{j=0}^{i-1}\frac{d-j}{d+a+j}\right)B_i(x,y).
$$

The diagonal multiplier is positive. Triangular inversion gives
$B_0=1$ and $|B_i|\le(a+2i)^{3i+1}$. Each multiplier solves the
finite cascade with rate $\lambda_i=2i(i+a-1)$ and tends to one as
$d\to\infty$ at fixed $i$. Thus [Spectral.expansion](../FlagAreas/Spectral/Expansion.lean)
identifies the density relative to the shifted Dirichlet probability with

$$
q_t(x,y)=\sum_{i=0}^\infty e^{-\lambda_i t} B_i(x,y).
$$

The bound is summable after damping, uniformly for $a$ bounded and
$t$ bounded away from zero. [Spectral.transition_limit](../FlagAreas/Spectral/Continuity.lean)
proves joint continuity including boundary points of the simplex.
For $t\ge1$, the error from the constant density is bounded by an
explicit constant depending only on $a$ times $e^{-2a(t-1)}$.
Time here is matrix time, corresponding to Jacobi time $2t$ in the paper.

**Checked projection identity.** [Spectral.action](../FlagAreas/Spectral/Action.lean)
integrates the triangular inversion against a Jacobi law. The block
$B_i(\cdot,y)$ evolves by the scalar $e^{-\lambda_i t}$. Integrate the
degree expansion against this same block and use uniqueness of exponential
series to isolate each coefficient. For the Dirichlet probability $D_u$
with parameters $1+|u_j|$, this yields

$$
\int B_j(x,z)B_i(z,y)\,D_u(dz)=\mathbf{1}_{i=j}B_i(x,y).
$$

[Closed](../FlagAreas/Spectral/Closed.lean) extends this identity, mass one,
and the Chapman–Kolmogorov identity to arbitrary endpoints on the closed
simplex when $n\ge2$. The proof uses existence of Jacobi laws only at
interior starts. Symmetry and composition through the interior give
strict positivity also at boundary pairs.

**Checked polynomial reproduction.** Each $B_i(x,\cdot)$ is a polynomial
of degree at most $i$. To see why its projection kills all monomials of
lower degree $d$, first apply $K_d$ to the block. The projection formula
makes this zero. [Energy](../FlagAreas/Spectral/Energy.lean) writes the
quadratic form of $K_d$ as a positive sum of squared moments, so each
moment of degree $d$ vanishes separately. Passing to the limit in the
finite multiplier formula recovers a degree-$d$ monomial using only
blocks $0,\ldots,d$. The same result for polynomial functions follows
by linearity in [Polynomial](../FlagAreas/Spectral/Polynomial.lean).

**Checked shifted Jacobi polynomials.** For positive $a,b$, use the
unnormalized beta weight $z^{a-1}(1-z)^{b-1}$ on $(0,1)$.
[Rodrigues](../FlagAreas/Jacobi/Rodrigues.lean) starts at $J_0=1/B(a,b)$
and uses the recursion
$J_{m+1}^{a,b}=zJ_m^{a+1,b}-(1-z)J_m^{a,b+1}$.
Taking differences of beta moments gives orthogonality to every power
below degree $m$. [Normalize](../FlagAreas/Jacobi/Normalize.lean) rescales
this polynomial to $P_m^{(b-1,a-1)}(2z-1)$ by its value $(b)_m/m!$ at $z=1$.
Lean verifies that its squared norm is

$$
B(a,b)\frac{(a+b+m-1)_m(a)_m(b)_m}{m!(a+b)_{2m}}.
$$

The finite expansion recovers every mixed power $z^j(1-z)^k$ of total
degree at most the cutoff.

**Checked multivariable normalization.** For $n+1$ coordinates and a
multi-index $\tau$ of length $n$, put $m=\tau_1$, $l=|\tau|-m$,
$a=1+|u_1|$ and $b=\sum_{j>1}(1+|u_j|)$. At a point $(z,(1-z)y)$,
the unnormalized polynomial is the tail polynomial at $y$ times

$$
(1-z)^l P_m^{(b+2l-1,a-1)}(2z-1).
$$

[Family](../FlagAreas/Koornwinder/Family.lean) uses homogeneous polynomials
so evaluation needs no division on simplex faces. Integration first over
the tail, then against the beta weight with second parameter $b+2l$,
gives [orthonormality](../FlagAreas/Koornwinder/Orthogonal.lean).
[Constant](../FlagAreas/Koornwinder/Constant.lean) verifies the formula
for $C_\tau$ by telescoping the ratios of beta integrals. These results
use the parameter range of the paper's transforms, $\kappa_j=1/2+|u_j|$.

**Checked multi-index expansion.** [Reconstruction](../FlagAreas/Koornwinder/Reconstruction.lean)
groups the terms of degree at most $d$ by the tail multi-index.
The one-variable reconstruction applies to the remaining first-coordinate
power and the unused powers of $1-z$. Induction recovers every monomial
of degree at most $d$. Projecting $B_d$ on this finite family yields

$$
B_d(x,y)=\sum_{|\tau|=d}P_\tau(x)P_\tau(y).
$$

[Expansion](../FlagAreas/Koornwinder/Expansion.lean) bounds the absolute
series by the two diagonal series and sums by degree. This gives the
§2.2 formula for all positive times, including endpoints on the boundary.
Each normalized polynomial is an eigenfunction of the integral operator
with eigenvalue $e^{-\lambda_{|\tau|}t}$ in matrix time.

**Checked continuous formula.** [ConditionalArea](../FlagAreas/ConditionalArea.lean)
constructs one continuous adapted area process that satisfies both the
finite-time and asymptotic results. At every positive time and frequency,
`Dirichlet.formula` gives the conditional transform as a function of the
endpoint. Lean proves continuity and strict positivity on the entire
relative interior and equality to conditional expectation almost surely.
The shifted and unshifted Jacobi laws and both reference weights enter
the formula. The endpoint proof uses the moment hierarchy.

**Finite-horizon change of measure.**
[Density](../FlagAreas/Change/Density.lean) defines the positive likelihood
as the radial power ratio times the exponential of a constant rate minus
the integrated angular potential. [Martingale](../FlagAreas/Change/Martingale.lean)
cancels the constant rate in the evolution after each past event.
The degree-zero equation gives the martingale property.
[Horizon](../FlagAreas/Change/Horizon.lean) proves equivalence and consistency
of the tilted probability measures. [Jacobi](../FlagAreas/Change/Jacobi.lean)
identifies the marginals at every earlier time with the shifted Jacobi law.
[Transform](../FlagAreas/Change/Transform.lean) gives the expectation identity
and separates the constant off-diagonal term for the horizontal process.
[Flow](../FlagAreas/Change/Flow.lean) treats the Jacobi moments as
measurable functions of the initial state. [Evolution](../FlagAreas/Change/Evolution.lean)
integrates their triangular equations against the distribution restricted to
any past event. [Events](../FlagAreas/Change/Events.lean) uses uniqueness
and the simplex approximation argument to prove the conditional transition
formula for all Borel sets and every horizon covering the observation times.
[Constant](../FlagAreas/Girsanov/Constant.lean) localizes observables
with constant drift. [Log](../FlagAreas/Girsanov/Log.lean) proves
the logarithmic radius equation in the rotated basis. [Tilt](../FlagAreas/Girsanov/Tilt.lean)
computes the squared length of the upper triangular shift and identifies
the likelihood as the corresponding stochastic exponential. [Exponential](../FlagAreas/Girsanov/Exponential.lean)
computes the exact joint Fourier and likelihood identity on finite
meshes, allowing unbounded predictable coefficients by Gaussian
integration. [Limit](../FlagAreas/Girsanov/Limit.lean) passes to a
subsequence and applies a complex version of Scheffé’s lemma using
conservation of the likelihood on past events.
[Brownian](../FlagAreas/Girsanov/Brownian.lean) identifies the resulting
shifted drivers up to the chosen horizon by uniqueness of characteristic
functions. The integrated shifts have adapted versions on the original
filtration via limits of past sums.

[Variation](../FlagAreas/Girsanov/Variation.lean) transports Itô sums
under absolutely continuous changes of measure, by a subsequence
argument and direct integration of the predictable finite variation
term. [Drift](../FlagAreas/Girsanov/Drift.lean) pairs the upper triangular
edges and sums their drift contributions using the simplex constraint.
[Equations](../FlagAreas/Girsanov/Equations.lean) also proves that the
angular correction vanishes term by term. [tilted_flag_sde](../FlagAreas/Girsanov/Flag.lean)
constructs the simultaneous realization, including the conditional area
formula and the change-of-measure model used in the Markov theorem.

## 6. Transfer to windings (§5)

**Generator-level limit complete.** [Angular.lean](../FlagAreas/Angular.lean)
adds $\sum_{j,k}B_{jk}\partial_{a_j a_k}$ to the joint generator.
The eigenvalue changes by $-Q_B(v)$, where $Q_B(v)=\sum_{j,k}B_{jk}v_jv_k$.
[Winding.lean](../FlagAreas/Winding.lean) solves the resulting expectation
equation. After rescaling, the new factor $\exp(-Q_B(u)/t)$ and the phase
from a fixed starting angle both converge to one. In particular, for
$B_{jk}=\mathbf{1}_{j=k}+(\mu^2-2)/2$ this gives the Berger correction in
`winding-transform`. This argument does not require independence of the
angular and radial coordinates or existence for arbitrary $B$.

**Frame construction checked.** Complete a given unit row to a unitary
matrix by a rank-one correction. Use the transposed frame and the usual
horizontal directions, with diagonal speed $b$. The row noise now has
the specified Berger coefficients for every speed. A barrier argument
and local logarithm charts give non-exit and the Dynkin equations.
[`Berger.sphere_winding`](../FlagAreas/Berger/Existence.lean) gives the
continuous conditional transform and joint limit. The construction also
proves existence for the shifted Jacobi moment problem at any interior
starting point.

**Ambient generator checked.** Contract the real Hessian against the row
covariances. At unit speed the second-order part is half the Euclidean
trace with the radial second derivative removed. The drift is the radial
derivative times $-(2n-1)/2$. At speed $b$ the additional term is
$(b^2-1)/2$ times the second derivative along common rotation.
`Berger.Model.diffusion` transfers all smooth tests and
`Berger.sphere_diffusion` supplies the resulting process from an initial
sphere point. The generator is specified extrinsically.

**Sphere uniqueness checked.** For a complex linear form $L$, the
generator on $L^p\overline{L}^q$ couples only to the same test and
the pair $(p-1,q-1)$. On any past event this gives a triangular
system of scalar ODEs. Compactness allows passage from the moments
to characteristic functions. Induction over observation times gives
[`Berger.Diffusion.law`](../FlagAreas/Berger/Law.lean) on the product
σ-algebra of all nonnegative times.

**Common rotation checked.** On the product of a sphere solution
and a real pre-Brownian process with measurable evaluations,
[`Berger.rotation_law`](../FlagAreas/Berger/RotationLaw.lean) identifies
the law of the whole rotated path with that of a solution at speed
$d$ when $d^2=b^2+c^2$. Independence from the Brownian past contributes
the Fourier factor at frequency $(p-q)c$. Fubini and differentiation
under the integral give the moment equations for every joint past event.

**Second process identity checked.** [Brownian](../FlagAreas/Berger/Brownian.lean)
applies Kolmogorov extension to the Gaussian projective family. Scaling
a standard Gaussian gives the fourth moment bound for the continuous
modification theorem. [LiftLaw](../FlagAreas/Berger/LiftLaw.lean)
reads the lifted coordinates measurably from the whole path and checks
the effect of rotation using a continuous logarithm. The theorem
`Berger.round_representation` applies to any speed $\sqrt{2}$ solution
started at a deterministic sphere point with nonzero coordinates.

**Unitary skew product checked.** [Circle](../FlagAreas/SkewProduct/Circle.lean)
identifies a one-dimensional unitary solution with a wrapped real Brownian
motion in law. [Derivative](../FlagAreas/SkewProduct/Derivative.lean)
differentiates expectations at two times on the product space.
The two partial derivatives add on the diagonal, supplying one missing
vertical generator. [Fair](../FlagAreas/SkewProduct/Fair.lean) recovers
the martingale problem for the enlarged set of directions.
[Stage](../FlagAreas/SkewProduct/Stage.lean) uses uniqueness at each step
and a finite product of independent Brownian inputs to identify the
full matrix path law for any deterministic starting frame.

**Section 5 representation checked.** [Row](../FlagAreas/SkewProduct/Row.lean)
identifies the projected full generator with the sphere generator at
speed $\sqrt{2}$. Independent column rotations leave the masses fixed
and add the Brownian inputs to the continuous arguments.
[`SkewProduct.representation`](../FlagAreas/SkewProduct/Representation.lean)
matches initial phases to a prescribed point and constructs all three
processes from the given flag and sphere point. It supplies both
identities of joint path laws. The flag area satisfies all partition
limits in probability. Standalone uniqueness for the affine martingale
problem would extend this construction to arbitrary affine solutions.

**Path conditioning and uniform Fourier estimate complete.**
The angular test argument accepts directions depending on the frame.
[Variance](../FlagAreas/Berger/Variance.lean) obtains the exact
Berger variance rate and the lower bound by weighted Cauchy–Schwarz.
[Support](../FlagAreas/Simplex/Support.lean) uses convergence of second
moments of the multinomial kernels to prove full support.
[Average](../FlagAreas/Winding/Average.lean) recovers the endpoint
transform by averaging over shrinking balls. This gives joint Borel
measurability in frequency and endpoint on the relative interior.
[Sphere](../FlagAreas/Winding/Sphere.lean) proves the Gaussian law given
the radial history and the endpoint bound for every interior point.
The bound is integrable in frequency for nonzero speed at positive times.

**Fourier inversion complete.** [Inversion/Test](../FlagAreas/Inversion/Test.lean)
identifies a probability measure with an integrable characteristic
function by testing Gaussian approximations against continuous functions
of compact support. The integral uses frequencies $-2\pi u$ to absorb
the Fourier normalization. [Winding/Density](../FlagAreas/Winding/Density.lean)
uses joint measurability and Fubini to obtain the characteristic identity
at almost every frequency for almost every endpoint. Dominated convergence
proves continuity of the inverse integral in both variables. Full support
extends nonnegativity to every interior point.
[Main](../FlagAreas/Winding/Main.lean) constructs the diffusion and
both conditional results at any nonzero speed.

**Fixed radial endpoints.** [Kernel](../FlagAreas/Bridge/Kernel.lean)
writes the Fourier numerator against the common simplex measure as

$$
J_u(t,x,y)=e^{-rt}\frac{h_u(x)h_u(y)}{B(1+|u|)}q_t^u(x,y),
\qquad h_u(x)=\prod_j x_j^{|u_j|/2}.
$$

Here $B$ denotes the multivariate beta function and $r$ the Fourier
decay rate including the Berger correction. This kernel is symmetric
and composes in time. The ratio $J_u/J_0$ is continuous in the frequency
and both interior endpoints. Thus the characteristic functions of the
laws conditioned on shrinking radial balls have a continuous limit.
[Lévy convergence and tightness](../FlagAreas/Bridge/Levy.lean) give a
probability law at every interior endpoint. [Law](../FlagAreas/Bridge/Law.lean)
identifies its characteristic function and, at nonzero speed, its density.
[Density](../FlagAreas/Bridge/Density.lean) proves joint continuity in all
variables, symmetry in the radial endpoints, evenness in the winding and
strict positivity at zero winding. This conditions only on squared moduli.

**Lifted semigroup.** [Convolution](../FlagAreas/Bridge/Convolution.lean)
takes the Fourier transform in the winding coordinate and
[Semigroup](../FlagAreas/Bridge/Semigroup.lean) exchanges radial and
frequency integrals using the Gaussian bound. Combining these identities
with composition of $J_u$ proves pointwise composition on the lift.
In [Turns](../FlagAreas/Bridge/Turns.lean) the reference measures are
uniform simplex probability and ordinary Lebesgue measure in turns.
Thus the lifted kernel is $(2\pi)^n q^0_t(x,y)V_t(y,2\pi v)$, with the
initial point and speed implicit in $V_t$. Integrating over $v$ gives
$q^0_t(x,y)$. This kernel is symmetric under exchange of endpoints and
negation of $v$.

**Wrapped angular density.** [Cells](../FlagAreas/Period/Cells.lean)
partitions Euclidean space into disjoint translates of the centered unit
cube with one face open in each coordinate. Against Haar probability on
the torus, the sum of the lifted densities therefore has Fourier
coefficients given by the integer samples of the joint transform.
[Characters](../FlagAreas/Period/Characters.lean) proves summability by
the Gaussian bound. [Series](../FlagAreas/Period/Series.lean) identifies
the periodization almost everywhere with the continuous Fourier sum,
using density of characters in the continuous functions.

**Fixed-point periodization.** [Angular](../FlagAreas/Period/Angular.lean)
sums the lifted midpoint formula in the winding index. For a fixed final
displacement the second angular factor is evaluated at that displacement
minus the integration variable. This makes the almost-everywhere
periodization applicable. Fourier expansion gives the product of the
two coefficients. [Composition](../FlagAreas/Period/Composition.lean)
integrates over the intermediate radius. The resulting coefficients are
those at the sum of the two times. Hence [Pointwise](../FlagAreas/Period/Pointwise.lean)
proves, for every interior pair and every displacement in turns,

$$
p_t(x,y,v)=\sum_{k\in\mathbb Z^n}\widetilde p_t(x,y,v+k).
$$

At zero displacement the zero-index summand is strictly positive.
Consequently the loop weights $\widetilde p_t(x,x,k)/p_t(x,x,0)$ define
a probability mass function.

**Conditioning on a near return.** [Rectangle](../FlagAreas/Loop/Rectangle.lean)
disintegrates the endpoint and changes angles to turns.
[Cells](../FlagAreas/Loop/Cells.lean) splits a near return into disjoint
angular balls around the integer vectors. The ball around $k$ selects
precisely the paths whose lifted displacement rounds to $k$ with the
half-open convention $(-1/2,1/2]$. [Polar](../FlagAreas/Loop/Polar.lean)
expresses the union using the sphere endpoint alone. Squared moduli
and principal arguments relative to the starting point give a
neighborhood basis as the common radius tends to zero.
[Continuity](../FlagAreas/Loop/Continuity.lean) and
[Average](../FlagAreas/Loop/Average.lean) give the two local limits after
division by the same reference volume.
[Loop.sphere](../FlagAreas/Loop/Main.lean) proves that the conditioning
event has positive probability for all sufficiently small positive radii.
The conditional probabilities converge to the loop weights for every
nonvanishing start, nonzero speed and positive duration.

**Midpoint bridge constructed.** [Path](../FlagAreas/Pinned/Path.lean)
puts the diffusion and its lift on a continuous path space.
[Sheets](../FlagAreas/Pinned/Sheets.lean) pushes each winding class
to the product of the uniform simplex and the torus, with density given
by that lift. [Condition](../FlagAreas/Pinned/Condition.lean) disintegrates
the entire path at the wrapped endpoint. [Midpoint](../FlagAreas/Pinned/Midpoint.lean)
proves that the square of the half-time density integrates to the full-time
return density. [Join](../FlagAreas/Pinned/Join.lean) takes the product
of two conditional laws at a midpoint sampled with that normalized square.
[Composition](../FlagAreas/Pinned/Composition.lean) sums over all pairs
of indices with difference $k$ and unfolds the result to the lifted semigroup.
[Glue](../FlagAreas/Pinned/Glue.lean) checks continuity and the winding
of the joined path using the logarithm lift. [Pinned.sphere](../FlagAreas/Pinned/Main.lean)
gives the exact loop probability under this construction. The [closed interval limit](../FlagAreas/Return/Weak.lean)
identifies this construction with the weak limit of conditional path laws.

**Exponential clock proved.** [StrongLaw](../FlagAreas/Clock/StrongLaw.lean)
combines time inversion with the fourth-moment continuity criterion
to get $B_s/s\to 0$ almost surely. For $r,a>0$ let
$R_s=r\exp(B_s+as)$ and $D_s=\int_0^s R_u^2\,du$.
[Growth](../FlagAreas/Clock/Growth.lean) bounds the integral from below
using its last unit interval and from above using the entire history.
[Inverse](../FlagAreas/Clock/Inverse.lean) gives $A=D^{-1}$ and
$A_t/\log t\to 1/(2a)$.
[Adapted](../FlagAreas/Clock/Adapted.lean) proves that $A_t$ is a stopping
time and $A_t=\int_0^t R_{A_u}^{-2}\,du$.

**Windings under the independent time change.**
[Transfer](../FlagAreas/Clock/Transfer.lean) proves weak convergence at
an independent random time by testing against bounded continuous functions
and applying dominated convergence. [Wind](../FlagAreas/Euclidean/Wind.lean)
proves that the winding of $Z_t=R_{A_t}X_{A_t}$ is precisely the winding
of $X$ at $A_t$, by lifting the logarithm.
[Limits](../FlagAreas/Euclidean/Limits.lean) applies the transfer theorem
and Slutsky's theorem. [Skew](../FlagAreas/Euclidean/Skew.lean) constructs
all ingredients for each prescribed start and gives both joint limits.

**Mixed moments before the time change.**
[Radial](../FlagAreas/Lamperti/Radial.lean) computes the exponential
growth rate of the conditional radial moment of degree $d$ as
$d(n-1)+d^2/2$. This cancels the top-degree term of the spherical
generator on $(Lz)^i\overline{(Lz)}^j$ with $d=i+j$.
[Rectangle](../FlagAreas/Lamperti/Rectangle.lean) combines the two
calculations on independent past events and
[Fair](../FlagAreas/Lamperti/Fair.lean) extends to their joint filtration.
[Envelope](../FlagAreas/Lamperti/Envelope.lean) controls radial powers
uniformly on compact time intervals by integrable random variables.
[Bound](../FlagAreas/Lamperti/Bound.lean) extends this to compensated
polynomials, allowing [Sample](../FlagAreas/Lamperti/Sample.lean) to
pass from deterministic grids to bounded stopping times. The sampling
lemma allows almost sure versions of past events.

**Fourier tests in spherical time.**
[Hit](../FlagAreas/Lamperti/Hit.lean) stops at the first time the
radius reaches a level, capped at a fixed horizon.
[Taylor](../FlagAreas/Lamperti/Taylor.lean) computes the flat Laplacian
of rectangular Taylor sums for $\exp(i\operatorname{Re}Lz)$.
[Series](../FlagAreas/Lamperti/Series.lean) applies bounded sampling
to these sums. [Approx](../FlagAreas/Lamperti/Approx.lean) passes
to the exponential on the stopped interval and
[Fourier](../FlagAreas/Lamperti/Fourier.lean) removes the cutoff using
the integrable envelope for the squared radius. This avoids any
assumption of exponential integrability for a lognormal radius.

**Euclidean Brownian identification proved.**
[Observed](../FlagAreas/Lamperti/Observed.lean) recovers the time-changed
history on each active event by sampling the adapted sphere process
on deterministic grids. [Physical](../FlagAreas/Lamperti/Physical.lean)
cancels the squared radius by changing variables in the integrated drift.
At an angular time capped by $A_t$ the compensated plane wave has norm
at most $1+t\|L\|_2^2/2$. This gives the limit as the deterministic
sampling horizon tends to infinity.
[Heat](../FlagAreas/Lamperti/Heat.lean) solves the resulting scalar
evolution equation on each past event.
[Increment](../FlagAreas/Lamperti/Increment.lean) removes the initial
phase by conditional expectation. [Normal](../FlagAreas/Lamperti/Normal.lean)
computes the dual characteristic function of the product of circular
Gaussians, with independent real and imaginary parts.
[Brownian](../FlagAreas/Lamperti/Brownian.lean) identifies the law of
each increment restricted to an arbitrary past event, proving independence.
The theorem `skew_brownian` packages the construction and both joint
winding limits for $n\ge 2$ and nonzero initial coordinates.

**Transfer to every Euclidean Brownian motion.**
[Law](../FlagAreas/Lamperti/Law.lean) determines finite-dimensional
distributions by induction on the latest observation time.
[Path](../FlagAreas/Lamperti/Path.lean) identifies measurable continuous
path versions. [Canonical](../FlagAreas/Lamperti/Canonical.lean) expresses
avoidance of the coordinate hyperplanes and the clock asymptotic as Borel
path events. The clock limit is tested first on rational times and extended
by continuity. [Windings](../FlagAreas/Lamperti/Windings.lean) transfers
the two limits from the constructed process. The winding is the continuous
argument increment. [Spitzer](../FlagAreas/Lamperti/Spitzer.lean) proves
the marginal $2/\log t$ limit by projecting a two-coordinate process
and using one-coordinate path uniqueness. This includes the case $n=1$
where the joint clock argument does not apply.

**Normalized spherical volume proved.**
[Gauss](../FlagAreas/Surface/Gauss.lean) integrates products of powers
of squared coordinate moduli against a Gaussian weight.
[Radial](../FlagAreas/Surface/Radial.lean) computes the same integrals
using mathlib's radial disintegration of Euclidean volume. Their ratio
with the zero-power integral gives the moments on the unit sphere.
[Uniform](../FlagAreas/Surface/Uniform.lean) identifies the squared
moduli with the uniform Dirichlet law.
[Rotations](../FlagAreas/Surface/Rotations.lean) proves coordinate phase
invariance using the cone formula for `Measure.toSphere`.
[Polar](../FlagAreas/Surface/Polar.lean) averages over torus translations
to obtain independent uniform phases.
[Transition](../FlagAreas/Surface/Transition.lean) gives the endpoint
density and the density for each winding class relative to this volume.
[Main](../FlagAreas/Surface/Main.lean) proves continuity and positivity
of the transition density at the initial point and states the pinned
loop ratio with that diagonal denominator.

## Construction of a frame law

**Continuity criterion proved.** [Dyadic](../FlagAreas/Construction/Dyadic.lean)
controls the distance between successive floor approximations by a summable
geometric sequence on each integer horizon. [Modification](../FlagAreas/Construction/Modification.lean)
bounds the probability of a bad edge by Markov's inequality. Summing over
the grid and applying Borel–Cantelli gives continuous paths. Convergence in
probability at each fixed time identifies the modification.

**Compact limit proved.** [Walk](../FlagAreas/Construction/Walk.lean) averages
over finite words of independent uniform choices. Its conditioning identity
allows dependence on every observation through the current step.
[Moments](../FlagAreas/Construction/Moments.lean) estimates a two-point
function $q$ and its square by induction, freezing the first argument.
[Limit](../FlagAreas/Construction/Limit.lean) takes a weak cluster point on
the full Borel product of compact state spaces, using the same filter for
all continuous tests. If $q$ dominates squared distance and the one-step
bounds hold with arbitrarily small error per unit time, the limiting law
satisfies the continuity criterion and starts at the specified point.

**Generator identity proved for continuous past tests.**
[Drift](../FlagAreas/Construction/Drift.lean) uses uniform continuity of
the generator and the second moment bound to control freezing the drift at
the left endpoint. [Derivative](../FlagAreas/Construction/Derivative.lean)
passes the estimate to the limit. The resulting error over duration $h$
is at most $2\varepsilon h + K_\varepsilon h^2$. The right derivative
therefore equals the expected generator against the same past test.
[Compensation](../FlagAreas/Construction/Compensation.lean) uses the
continuous version, the fundamental theorem of calculus and Fubini to
prove the zero-mean identity for compensated increments.

**Past events and martingales proved.** [Past](../FlagAreas/Construction/Past.lean)
generates a filtration using events with almost sure bounded continuous
indicator approximations. This includes all observations of the continuous
version by approximation of closed sets. A π-system argument extends the
integral equality to this filtration. [Martingale](../FlagAreas/Construction/Martingale.lean)
proves adaptedness of the accumulated drift and the martingale property.
[Complex](../FlagAreas/Construction/Complex.lean) combines real and imaginary
parts and yields the local test used by the matrix problem.

**Matrix walks complete.** Choose a uniform pair of indices and a fair
sign at each step of duration $d=2^{-k}$. Multiply the frame on the right
by $\exp(\pm n\sqrt{d}\,D_{ij})$. [Taylor](../FlagAreas/Construction/Taylor.lean)
controls the remainder uniformly on compact parameter spaces. Averaging the
two signs cancels the first-order term. The factor $n^2$ in the second-order
term cancels the uniform choice of indices. [Jump](../FlagAreas/Construction/Jump.lean)
verifies consistency, including for a frozen reference frame.

[FrameControl](../FlagAreas/Construction/FrameControl.lean) chooses scaled
Euclidean coordinates so their squared distance dominates squared operator
distance. Consistency and compactness bound the expected one-step change of
this test by $C d$. [Distance](../FlagAreas/Construction/Distance.lean)
uses the fixed finite number of equally likely jumps to bound each squared
displacement by $2n^2 C d$, then deduces the fourth-moment inequality.
[Solution](../FlagAreas/Construction/Solution.lean) assembles the solution
for any skew-Hermitian family and any deterministic frame.

## Driving Brownian motion (§3.1)

[Limit](../FlagAreas/Driver/Limit.lean) and [Interval](../FlagAreas/Driver/Interval.lean)
construct adapted limits for smooth two-point functions vanishing on
the diagonal and recover the same increments on subintervals.
[Fourier](../FlagAreas/Driver/Fourier.lean) freezes a plane wave at each
mesh point. Its predictable correction cancels in expectation by the
matrix problem. A telescoping estimate controls the remaining terms
using compactness and path continuity. This works whenever the real
part of the diagonal symbol is constant.

[Jets](../FlagAreas/Driver/Jets.lean) computes the symbol from the two
directional derivatives. The pairing of a skew-Hermitian matrix with
the square of another vanishes. Hence the imaginary drift disappears
for the trace coordinates of the relative frame increment.
[Noise](../FlagAreas/Driver/Noise.lean) combines the coordinate limits
and obtains the conditional Fourier formula for arbitrary skew directions.

[Distribution](../FlagAreas/Driver/Distribution.lean) identifies
the increment law on each past event for diagonal covariance rates.
This includes the full and horizontal bases, with zero diagonal rates
in the latter. [Continuity](../FlagAreas/Driver/Continuity.lean)
uses Gaussian fourth moments and limits of dyadic samples from the
left to retain adaptedness to the original filtration.

[Clip](../FlagAreas/Driver/Clip.lean) approximates each increment on
a fixed partition by finer sums inside that interval, then selects a
diagonal sequence. [Weight](../FlagAreas/Driver/Weight.lean) controls
the error of replacing a coarse left coefficient by the refined left
coefficient using stopped second moments. Consequently Itô integration
of a smooth matrix coefficient against a two-point limit amounts to
multiplying the increment by that coefficient before taking the limit.

[Riemann](../FlagAreas/Driver/Riemann.lean) approximates ordinary time
integrals on arbitrary meshes. For zero first derivatives, the plane
wave calculation gives a compensated limit with characteristic function
identically one. [FiniteVariation](../FlagAreas/Driver/FiniteVariation.lean)
deduces equality almost surely at each fixed time with the integral of
half the sum of directional second derivatives.

[Remainder](../FlagAreas/Driver/Remainder.lean) subtracts the
first-order terms of a smooth increment and uses the finite variation
calculation on the resulting error. For differences of observables this
gives an Itô equation by telescoping. [Matrix](../FlagAreas/Driver/Matrix.lean)
applies this to all real linear forms, using the trace basis expansion
for the velocity and the sum of squares for the correction. The resulting
drivers are recovered on the original filtered space.
[Existence](../FlagAreas/Driver/Existence.lean) combines the construction
with `projected_flag_theorem`. [GaussianArea](../FlagAreas/GaussianArea.lean)
retains the horizontal equation and the lift in `gaussian_flag_sde`.

[Local](../FlagAreas/Driver/Local.lean) removes a pivot cutoff using
compactness of each finite piece of an interior trajectory.
[Harmonic](../FlagAreas/Driver/Harmonic.lean) applies a second, smaller
cutoff to the observable so that near each active left endpoint the
original directional derivatives are unchanged. The resulting local
Itô equation applies to observables with zero generator in the chart.
[Ratios](../FlagAreas/Driver/Ratios.lean) specializes it to affine
coordinates using the vanishing sum of accelerations in §3.2.

### Quadratic covariation and the Stratonovich equation (§3.1)

[Signs](../FlagAreas/Stratonovich/Signs.lean) proves second and fourth
moment bounds for a finite sum with random signs. [Randomize](../FlagAreas/Stratonovich/Randomize.lean)
uses the resulting lower bound on its tail to deduce vanishing energy
from convergence in probability for every deterministic array of signs.
[Mask](../FlagAreas/Stratonovich/Mask.lean) marks selected coarse cells
in a common refinement and applies the stopped comparison estimate twice.
[Energy](../FlagAreas/Stratonovich/Energy.lean) passes to the stochastic
increment on each coarse cell. The sum of squares of all cell errors
converges to zero in probability.

[Cauchy](../FlagAreas/Stratonovich/Cauchy.lean) then allows both factors
of a bracket sum to be replaced by smooth local approximations.
[Bracket](../FlagAreas/Stratonovich/Bracket.lean) identifies the limit
from the product of the first directional derivatives.
[Correction](../FlagAreas/Stratonovich/Correction.lean) uses expansion in
the trace basis to compute the sum of the matrix brackets.
[Matrix](../FlagAreas/Stratonovich/Matrix.lean) proves that the symmetric
sum equals the left sum plus half the bracket, whose limit cancels the
Itô drift in either model. This yields the projected theorem starting
from the matrix Stratonovich equation and its Itô realization.

### Rotation into radial coordinates (§3.3)

[Freeze](../FlagAreas/Rotate/Freeze.lean) splits the joint law of a
past observation and the next Brownian increment, then iterates the
conditional Fourier identity. [Pair](../FlagAreas/Rotate/Pair.lean)
extends two-point integration to locally smooth first arguments by
cutting off the pivot product. [Composition](../FlagAreas/Rotate/Composition.lean)
proves that integrating a new coefficient against such a limit amounts
to multiplying the two-point integrand on the left. [Rows](../FlagAreas/Rotate/Rows.lean)
passes the Fourier identity to locally smooth stochastic integrals
of constant variance rate on the chart.

[Family](../FlagAreas/Rotate/Family.lean) applies this formula to all
linear combinations of rows. The resulting product increment law gives
fourth moments and continuous adapted versions for the rotated family.
[Transfer](../FlagAreas/Rotate/Transfer.lean) proves the substitution
rule by comparison with the same two-point sums in both bases.

[Phase](../FlagAreas/Polar/Phase.lean) and [Twist](../FlagAreas/Polar/Twist.lean)
use the unit complex number obtained by normalizing the product of
one pivot entry and the conjugate of another. The real and imaginary
directions of each pair rotate together, preserving their joint law.
[Edges](../FlagAreas/Polar/Edges.lean) and [Pull](../FlagAreas/Polar/Pull.lean)
recover the two coordinate velocities, with opposite signs at the two
ends of a radial edge. [Drift](../FlagAreas/Polar/Drift.lean) computes
the second derivatives. [Radial](../FlagAreas/Polar/Radial.lean)
proves the radial SDE by the rotation substitution rule.

[Argument](../FlagAreas/Polar/Argument.lean) and
[Angular](../FlagAreas/Polar/Angular.lean) compare local logarithmic
increments with their first-order noise. [Vanishing](../FlagAreas/Rotate/Vanishing.lean)
removes the remainder by localization. The lower triangle drives
the lifted angles, with symmetric signs at the two ends of each edge.
[PolarArea](../FlagAreas/PolarArea.lean) combines the two simultaneous
equations and the conditional laws on the horizontal space.

## Uniqueness of the matrix law

**Complete for fixed skew directions.** [Event](../FlagAreas/Uniqueness/Event.lean)
differentiates expectations restricted to an event at time $s$. For each
smooth test $F$, [Translation](../FlagAreas/Uniqueness/Translation.lean)
uses the family $F(U_{s+t}W)$ indexed by a unitary frame $W$. Right jumps
of $U$ are left jumps of $W$. At a maximum over $W$, a finite average of
the test differences is nonpositive. [Maximum](../FlagAreas/Uniqueness/Maximum.lean)
uses this to compare two evolutions after subtracting a small linear time
penalty. [Compare](../FlagAreas/Uniqueness/Compare.lean) propagates agreement
of expected smooth tests from time $s$ to every later time.

[Marginal](../FlagAreas/Uniqueness/Marginal.lean) passes to laws on matrix
entries using characteristic functions of finite measures. Intersecting
with an event at the new time preserves the comparison hypothesis.
[Cylinder](../FlagAreas/Uniqueness/Cylinder.lean) inducts over observation
times, then extends from finite intersections to the product σ-algebra.
This permits distinct probability spaces, filtrations and random starting
frames with equal initial laws.

## Equality of full and horizontal projected laws

**Complete.** [Basis](../FlagAreas/Symmetry/Basis.lean) contracts the
second derivatives against the conjugated trace basis.
[Operator](../FlagAreas/Symmetry/Operator.lean) proves right equivariance of
the full generator under every unitary matrix, and of the horizontal
generator under the diagonal torus. [Haar](../FlagAreas/Symmetry/Haar.lean)
identifies a vertical jump with a phase change. The jump leaves a Haar
average unchanged. Thus [Evolution](../FlagAreas/Symmetry/Evolution.lean)
obtains the same comparison equation for the two averaged problems.

[FlagMeasure](../FlagAreas/Symmetry/FlagMeasure.lean) gives nested flags
the quotient σ-algebra induced by the matrix entries. Averaging over a
uniform independent phase makes the initial comparison depend only on
the initial flag distribution. [FlagLaw](../FlagAreas/Symmetry/FlagLaw.lean)
proves equality of the path laws, allowing arbitrary initial flag laws
and no chart restriction. This comparison covers projections of matrix
solutions.

## Normal homogeneous Laplacian on flags (§§2.1, 3.2)

[Haar](../FlagAreas/Normal/Haar.lean) constructs bi-invariant unitary
probability measure. [Green](../FlagAreas/Normal/Green.lean)
differentiates right invariance along one-parameter subgroups, then
integrates the sum of squares by parts.
[Descent](../FlagAreas/Normal/Descent.lean) removes vertical fields
and proves independence of column phases and ambient extensions.
[Volume](../FlagAreas/Normal/Volume.lean) uses the quotient σ-algebra
and pushforward probability. [Gradient](../FlagAreas/Normal/Gradient.lean)
identifies the horizontal dual vector for every real test, and shows
that the pairing equals the trace metric on these gradients.

[Weak](../FlagAreas/Normal/Weak.lean) proves the weak Laplace equation
and symmetry on the quotient. [Separate](../FlagAreas/Normal/Separate.lean)
uses the squared differences of ordered line projectors to separate
distinct flags. [Unique](../FlagAreas/Normal/Unique.lean) applies a smooth
bump in that distance and positivity of Haar measure on open sets to
prove pointwise uniqueness among functions continuous on the quotient.

[Topology](../FlagAreas/Normal/Topology.lean) embeds nested flags in
a finite product of complex matrix spaces. [Borel](../FlagAreas/Normal/Borel.lean)
identifies its Borel structure with the quotient measurable space.
[Problem](../FlagAreas/Normal/Problem.lean) formulates a global problem
on that compact space and projects both matrix solutions. The scalar
barrier tests descend, proving non-exit whenever the initial pivot
weights are positive. [Chart](../FlagAreas/Normal/Chart.lean) uses a
zero extension across the chart boundary to recover the affine problem.
This transfers the partition and long-time area results to any global
solution started in the chart.

[Action](../FlagAreas/Normal/Action.lean) proves unitary equivariance
of the operator and the problem. A unitary change of frame puts any
fixed initial flag into a chart. [Global](../FlagAreas/Normal/Global.lean)
uses this reduction to prove uniqueness from arbitrary fixed flags.

[Pair](../FlagAreas/Normal/Pair.lean) proves joint continuity of the action
and of expectations over a past event. [Forward](../FlagAreas/Normal/Forward.lean)
identifies the two partial derivatives for a flag at one time acted on by
independent unitary motion at another. [Backward](../FlagAreas/Normal/Backward.lean)
runs the second time backwards, making the expectation constant.
[Transition](../FlagAreas/Normal/Transition.lean) separates measures by
characteristic functions of the projector entries and obtains the transition
law on every past event. [Law](../FlagAreas/Normal/Law.lean) iterates this
identity on cylinders for any two solutions with the same initial law.

[Start](../FlagAreas/Normal/Start.lean) adjoins an independent random
initial flag. It checks the generator identities on sections of every event
in the enlarged filtration and uses the compact-state martingale criterion
in [Fair](../FlagAreas/SkewProduct/Fair.lean). This gives existence for
arbitrary initial laws. [Stationary](../FlagAreas/Normal/Stationary.lean)
pushes Haar invariance through the action to prove invariance of the
one-time marginals under the normalized quotient volume.

[Feller](../FlagAreas/Normal/Feller.lean) proves joint continuity
on continuous tests, the initial identity and the semigroup law.
[Grid](../FlagAreas/Normal/Grid.lean) rounds a finite stopping time up
on a countable grid. For an event known at the stopping time, each
slice is measurable at its grid point. [Strong](../FlagAreas/Normal/Strong.lean)
takes limits by path continuity and dominated convergence, then uses
projector tests to identify the entire conditional transition measure.

[Inverse](../FlagAreas/Normal/Inverse.lean) shows that inversion preserves
the full matrix generator. Matrix uniqueness then gives inversion symmetry
of motion from the identity. [Balance](../FlagAreas/Normal/Balance.lean)
combines it with volume invariance to obtain detailed balance on arbitrary
Borel rectangles and symmetry in law of stationary pairs.

[Future](../FlagAreas/Normal/Future.lean) represents the conditional
probability of a future observation event by a measurable function of
the current flag. Detailed balance gives the backwards transition identity
for these events. [Reversal](../FlagAreas/Normal/Reversal.lean) compares
the forward and reversed observations by induction over finite time sets,
then extends the equality to the path σ-algebra.

[Right](../FlagAreas/Normal/Right.lean) realizes right multiplication by
a unitary matrix as a real isometry of complex Euclidean space.
[Uniform](../FlagAreas/Normal/Uniform.lean) integrates a random sphere
point acted on by a Haar unitary in both orders to identify the pivot law.
[Initial](../FlagAreas/Normal/Initial.lean) centers the barrier on events
where its initial value is bounded. A countable union removes that bound
without any initial log moment hypothesis. [Typical](../FlagAreas/Normal/Typical.lean)
deduces non-exit and the simultaneous affine equations under quotient volume.

[Restart](../FlagAreas/Normal/Restart.lean) translates the localizing times,
increments of the stopped martingales and drift integrals by a deterministic
time. Once a given weight is positive it stays positive almost surely.
[Entrance](../FlagAreas/Normal/Entrance.lean) applies the mean value theorem
to the expected regularized log barrier. If the probability of zero at time
$t>0$ is $p$, its value at each earlier time is at least $p$. The generator
at zero gives
$$
2tp\le \delta(2(n-1)t+1)-\delta\log\delta,\qquad 0<\delta\le 1.
$$
Taking $\delta$ to zero removes any boundary mass. Non-exit from a countable
sequence of positive restart times then gives simultaneous entrance.

## Random initial frames

[Frame](../FlagAreas/Mixture/Frame.lean) proves that a motion from the
identity multiplied on the left by an independent frame solves the same
matrix problem on the enlarged filtration. This applies to horizontal
noise as well as full unitary noise.

[Limit](../FlagAreas/Mixture/Limit.lean) integrates convergence in
probability and weak convergence over the independent starting frame.
[Horizontal](../FlagAreas/Mixture/Horizontal.lean) obtains a single measurable
area functional for that initial distribution. [Area](../FlagAreas/Mixture/Area.lean)
uses uniqueness of the global flag law to transfer this functional and its
joint Cauchy limit to any affine solution. This also applies after a fixed
positive delay to every global solution.

## Transport between filtrations

[Weight](../FlagAreas/Immersion/Weight.lean) preserves transition formulas
under a density measurable at a given time. [Compare](../FlagAreas/Immersion/Compare.lean)
matches the weighted laws on the full path space by cylinder induction.
[Density](../FlagAreas/Immersion/Density.lean) transfers each past event
to a Radon–Nikodym weight on the second process, bounded by one.
[Transport](../FlagAreas/Immersion/Transport.lean) deduces the martingale
identities in the original filtration, including for past events outside
the natural flag filtration.

[Integral](../FlagAreas/Immersion/Integral.lean) reads a drift integral
using past dyadic approximations. [Test](../FlagAreas/Immersion/Test.lean)
transfers the resulting compensated tests between realizations.
[Lift](../FlagAreas/Immersion/Lift.lean) and [Recovered](../FlagAreas/Immersion/Recovered.lean)
construct an adapted matrix from the flag and its area.
[Identify](../FlagAreas/Immersion/Identify.lean) proves indistinguishability
of continuous area versions on nonnegative times.
[Reconstruct](../FlagAreas/Immersion/Reconstruct.lean) proves that the
recovered matrix solves the horizontal martingale problem in the given
filtration, for any initial distribution in the chart.

[Winding](../FlagAreas/Immersion/Winding.lean) identifies the pivot
arguments of the reconstructed frame by uniqueness of the logarithmic lift.
[History](../FlagAreas/Immersion/History.lean) factors conditional expectations
through the stopped weight record and transfers them across indistinguishable
paths. [Gaussian](../FlagAreas/Immersion/Gaussian.lean) applies both arguments
to obtain the Gaussian law and the joint product law of increments for
any continuous area version, allowing a random initial flag in the chart.

[Joint](../FlagAreas/Immersion/Joint.lean) transfers local test identities
to the given flag and its area on one event of probability one.
[System](../FlagAreas/Immersion/System.lean) combines this with the
Itô and Stratonovich equations on the original filtration. The result
after a positive delay uses instantaneous entrance into the chart and
the restarted filtration.

[Ratio](../FlagAreas/TwoPoint/Ratio.lean) rewrites the fixed-start
answer of §4.3 using the symmetric spectral kernels and extends its
absolute bound by full support. [Test](../FlagAreas/TwoPoint/Test.lean)
tests the conditional identity on Borel sets of endpoint pairs.
[Mixture](../FlagAreas/TwoPoint/Mixture.lean) integrates these identities
over an independent initial frame. [Transfer](../FlagAreas/TwoPoint/Transfer.lean)
uses uniqueness of the matrix path law for the joint observation of
initial and final weights and winding. [Flag](../FlagAreas/TwoPoint/Flag.lean)
transfers the identity to any continuous area version of the given diffusion.

[Append](../FlagAreas/TwoPoint/Append.lean) prefixes arbitrary partitions
by uniform meshes to prove area additivity. [Restart](../FlagAreas/TwoPoint/Restart.lean)
restarts the matrix equation and proves the corresponding identity for
lifted arguments. [Increment](../FlagAreas/TwoPoint/Increment.lean) applies
both conditional formulas after restarting the flag diffusion.

[Event](../FlagAreas/TwoPoint/Event.lean) preserves the martingale
problem and all area sums under normalized restriction to an initial
event. A π-system argument upgrades the transformed identities to the
join of two σ-fields. [Past](../FlagAreas/TwoPoint/Past.lean) applies
this to the past and final radial vector. [Stable](../FlagAreas/TwoPoint/Stable.lean)
applies the random-start limit under each conditional law.

[Cover](../FlagAreas/Bundle/Cover.lean) obtains the covering map from
the product of the angle coverings and identifies every fiber.
[Connection](../FlagAreas/Bundle/Connection.lean) defines the one-form
on ambient matrices, checks torus invariance and computes its value on
each vertical generator and its kernel on skew directions.
[Pullback](../FlagAreas/Bundle/Pullback.lean) differentiates the chart
and pivot angle along curves, proving that the area step evaluates the
negative of the base form on the chord. [Vertical](../FlagAreas/Bundle/Vertical.lean)
identifies the kernel of the chart differential and the metric of the
angular directions.

[Integral](../FlagAreas/Bundle/Integral.lean) reduces every weighted
endpoint sum of the connection to the same scaled diagonal driver sum.
[Residual](../FlagAreas/Bundle/Residual.lean) subtracts the localized
connection from the winding minus area and checks zero first derivatives
and zero total drift, including the vertical directions.
[Split](../FlagAreas/Bundle/Split.lean) removes the cutoff using the
minimum pivot modulus on compact time intervals, then identifies any
continuous area version by indistinguishability.

[Extract](../FlagAreas/Bundle/Extract.lean) reads the diagonal signal
by subtracting a measurable area version from the winding in a pivot chart.
[Independence](../FlagAreas/Bundle/Independence.lean) applies that same
functional to the skew product, where it returns the independent input.
[Random](../FlagAreas/Bundle/Random.lean) integrates the path-law comparison
over random starts. [Rotate](../FlagAreas/Bundle/Rotate.lean) uses Haar
averaging and Fubini to choose a single left translation placing almost
every starting frame in the chart. The reconstructed noise is unchanged
and the flag action is invertible.

[Complex](../FlagAreas/Algebra/Complex.lean) assembles finite complex
linear combinations of real limits in probability.
[Bracket](../FlagAreas/Algebra/Bracket.lean) expands the skew-Hermitian
matrix driver in the orthonormal directions and contracts the resulting
covariations, using skew symmetry for conjugated entries.
[Matrix](../FlagAreas/Algebra/Matrix.lean) sums the entry errors to pass
from real-linear probes to operator norm convergence of matrix integrals.

## Pathwise uniqueness for §3.1

`Strong.isometry` computes the second moment of a predictable scalar sum on an arbitrary deterministic mesh. Each step uses independence from the past and the one-dimensional Gaussian moments, also valid at variance zero. `Strong.contract` applies this result to the stochastic terms and weighted Cauchy–Schwarz to the drift. On each finite horizon an exponential time weight makes the update contract by a factor of one half in a uniform bound on the second moments of all unit linear probes. Truncation by the squared limit passes this bound through convergence in probability.

`Strong.pathwise` iterates the estimate for the difference of two continuous adapted solutions. Applying the resulting zero bound to the real and imaginary entry probes, then using continuity from dyadic times, gives equality for all times on one event of probability one. The hypotheses are `ContinuousFrame`, `Brownian`, `Ito` and equality almost surely at time zero. Neither solution needs a martingale problem or a prescribed construction.

## Recovering §3.1 solutions from observed inputs

`Strong.predict` iterates the matrix update on approximations measurable in a smaller filtration. It clips the scalar predictors at a compact frame bound. This controls the mean-square error even though the equation itself only assumes convergence of the stochastic sums in probability. `Strong.probe_version` gives a measurable version on every subfiltration retaining the initial data and Brownian motion. `Strong.factor` takes the subfiltration generated by the initial frame and stopped drivers. Dyadic limits and measurable extension from the unitary group yield `Strong.solution_map` for the whole matrix. This construction first obtains the functions under the given input law.

## Strong existence for §3.1

`Strong.matching` proves that the initial distribution and rates determine the joint input law. The proof compares restricted laws on initial events, propagates them by convolution with the Gaussian increment law, and inducts on finite time cylinders. `Strong.realize` transports a weak solution to a space with matching inputs. A measurable dyadic regularity criterion preserves continuity, and transfer of finite sums preserves both the Itô equation and the recovery formula. `Strong.strong` starts with a weak solution from the walk construction, mixed over initial frames, and realizes it on the prescribed space. The full and horizontal cases are `Strong.full` and `Strong.horizontal`. Uniqueness compares the result with any continuous adapted frame satisfying just the Itô equation and initial condition.

## Equivalence of the §3.1 equations

The converse direction must preserve tests on every past event in the supplied filtration. `Strong.split` factors the input law on such an event as the restricted law of the stopped input times the unchanged future increment law. `Strong.match_event` uses the Radon–Nikodym derivative of that restricted law to weight the reference space at the same time. This transfers the entire input distribution, so `Strong.transfer_problem` gives the martingale identities on the new filtration. Pathwise uniqueness identifies this realization with any supplied continuous adapted Itô solution. Consequently `Strong.iff_ito` needs no assumption of driver recovery, and `Strong.converse` proves recovery as well as the matrix problem.

## Multiplicative flow and joint increments

`Strong.move_ito` handles a left multiplier measurable at time zero. Matrix operator norm convergence allows a different linear probe on each sample. `Strong.restart` splits the driver recovery sums at a deterministic time and applies the restarted martingale problem. Pathwise uniqueness gives `Strong.flow` almost surely for all elapsed times, with the restart time fixed. `Strong.increments` proves that the path of pairs of relative frames and future Brownian increments has the same law at every deterministic restart time even after restriction to a past event, up to its probability factor.

## Strong Markov property for matrix increments

`Strong.stopped_law` passes the deterministic conditional law to an arbitrary finite stopping time by rounding up and testing bounded continuous functions. `Strong.stopping` applies this result to a countable array of dyadic observations of the relative matrix and driving increments. A measurable extension recovers both entire continuous future paths at once. The result also proves almost-everywhere measurability of the stopped path and permits unbounded finite stopping times.

## The product Fubini–Study metric in §3.2

`Projective.fs` is the affine squared speed with numerator given by the Hermitian Gram determinant. `Projective.pullback` evaluates it on the chart differential, subtracting the component along the unit column. `Projective.metric_split` splits the trace metric into half the sum of those speeds and the vertical contribution. In particular `Projective.isometry` applies to every horizontal generator.

`Projective.Tangent` fixes the pivot and linearizes the off-diagonal entries of the column Gram matrix. Removing the diagonal part of the body velocity gives an explicit inverse to the horizontal differential. `Projective.velocities` proves that every such velocity is realized by a curve and conversely. This identifies the metric on the affine locus directly, independently of the analytic atlas below.

## Projective Brownian columns in §3.2

`Projective.restrict_column` computes the generator on a single affine column from the second jets. Only mixed derivatives survive. `Projective.inverse_gram` inverts the Hermitian matrix of the squared speed verified by `Projective.form`, on indices excluding the pivot. To pass to the process, `Projective.extension` extends compactly supported single-column tests to invariant ambient matrix tests, since pulling the test back to all columns does not preserve compact support. `Projective.column` then applies the invariant martingale problem. It keeps the pivot coordinate equal to one.

## Dependence in the first remark after §3.2

For a fixed row, each column has positive probability of carrying more than one half of the total mass at positive time. Two distinct columns cannot do this together. The proof uses the support of Jacobi laws and the horizontal mixture, restarting after half the elapsed time to admit initial distributions on the chart boundary. The squared mass is a measurable function of its own affine column on the full-measure chart, so the contradiction to independence passes to those columns.

## Markov property for the Berger sphere

For nonzero Berger speed and dimension at least two, `Doob.transition` uses
the spherical density on regular starting points at positive times and the
Dirac law at time zero. Its extension off the regular sphere is only a
measurability convention. `Doob.propagate` requires regularity almost surely
at the observation time. Averaging the deterministic-start moment equations
over the law on a past event gives the same evolution and initial moments as
the original process. `Doob.path_markov` then transfers the identity to the
continuous path model used for the pinned loop.

## Pointwise composition on the sphere

The torus displacement adds under changes of reference vector, including
crossings of the cut in the principal argument. `Doob.symmetric` reverses
the winding lattice. `Doob.convolution` integrates the onward density under
the lifted law and uses the radial Fourier composition theorem. This gives
the identity even for coincident endpoints, where an equality of measures
alone would leave the density unspecified.

## Pinned histories through the midpoint

`Doob.first` disintegrates the squared midpoint density against the two
conditionally independent halves. One factor recovers the original path
measure and the other is the heat density of the remaining return. By
`Doob.backward`, the identity holds for any measurable position history
up to a time in the first half, including the midpoint (`Doob.early`).

## Reversing the second half

The midpoint density restricted to a first-half event is `Doob.part`.
`Doob.pair_events` integrates it along the other half. Symmetry gives
self-adjointness of the transition operator on nonnegative measurable
functions. `Doob.Dual` relates the restricted forward density to a
conditional weight on the reverse path. The identity survives both
advancing the time and intersecting with an observation event. At a positive
remaining time, `Doob.Dual.finish` evaluates the return factor.

## Full bridge identity

`Doob.cylinder` matches ordered observations on either side of the
midpoint. Extending from finite cylinders gives `Doob.bridge_law` and
`Doob.history_formula` for every measurable position history strictly
before the return time. `Doob.sphere` combines these laws with the
pathwise loop and winding assertions for the same probability measure.

## Independence of the pinned realization

`Doob.unique` proves that histories before the return together with the
terminal point determine the closed-interval law. On each finite cylinder,
replace every observation at or after the horizon with the fixed endpoint.
`Doob.read_eq` recovers the winding from the stopped path by the original
mesh formula. Thus `Doob.winding` does not assume that the given realization
was sampled by conditional halves.

## Strict positivity of all winding sectors

`Positive.entire` extends the Fourier integral along any line through zero
to an entire function of one complex variable. Gaussian decay supplies an
integrable bound for the derivative on each disk. Its real part on the real
line is analytic and positive at zero, so every neighborhood of a target
displacement contains a positive value. The covering semigroup then
integrates a product positive on an open set. `Positive.pdf_pos`,
`Positive.heat_pos` and `Positive.sector` give strict positivity for the
lift, the wrapped kernel and each winding probability.

## Conditional transitions of the loop

Strict positivity implies that Berger transition probabilities and
normalized spherical volume have the same null sets for regular starts at
positive times. The pinned and ordinary histories are equivalent strictly
before return. For an observation at time s and a later time r strictly
before T, `Doob.pinnedStep` multiplies the ordinary transition by the ratio
of return densities at r and s. `Doob.pinned_prob` proves normalization
at every regular start and `Doob.conditional` checks the defining identity
on every measurable history event.

## Berger integration by parts

`Metric.column_law` identifies the full law of a Haar column by
unitary invariance. `Metric.symbol_sum` computes the covariance on any
pair of real-linear complex forms. Lifting a test to a matrix column
identifies both its Laplacian and the product of first derivatives.
`Metric.green` descends the Haar Green identity for all speeds.

## Berger gradient and weak Laplacian

The metric scales squared length along the Hopf field by the inverse
squared speed and leaves horizontal lengths unchanged. For nonzero speed,
`Metric.positive`, `Metric.gradient_eval` and `Metric.inverse_metric`
verify positivity, gradient duality and the inverse tensor identity.
`Metric.weak` identifies twice the real generator by integration by parts.
`Metric.unique` uses smooth bump tests and Haar support to prove uniqueness
on the sphere among continuous ambient representatives.

## Real weak martingale problem

`Metric.Problem` uses real ambient tests and any continuous representative
satisfying the weak identity. `Metric.problem` projects complex tests to
real ones. Conversely `Metric.Problem.diffusion` constructs compatible
martingale versions of both components using compact bounds, then combines
them and stops at deterministic levels. The equivalence and uniqueness
hold for nonzero speed and positive complex dimension.

## Global sphere starts

`Spherical.sectionFrame` is a measurable rank-one completion of the
starting column, with a separate value off the sphere. Multiplication by
an independent unitary solution realizes the desired law in
`Spherical.start`. `Spherical.metric_start` gives the corresponding weak
metric problem without a coordinate regularity assumption.

## Simultaneous sphere entrance

A column of the horizontal frame inherits simultaneous entrance from
the global flag process. Independent common rotation preserves the
coordinate zero sets and recovers every Berger speed in law. A countable
family of delayed continuous-path events transfers this property to
any solution, including a random start on coordinate hyperplanes.

## Positive-time support for every initial distribution

At any strictly positive observation time, `Spherical.past_law` identifies
the later transition. With nonzero speed and complex dimension at least two,
`Spherical.past_null` gives equivalence to volume on positive-mass past
events. Inserting an intermediate observation allows the past event in
`Spherical.irreducible` to be taken at time zero as well.

## Global sphere Markov property

`Spherical.restart` and `Spherical.on_event` preserve the martingale
problem after shifting time and conditioning. `Spherical.Driver.mixed`
realizes the global law by the measurable starting frame and an independent
matrix motion. `Spherical.Driver.future` identifies the full future path
on past events, including zero speed and singular starting points.

## Feller and strong Markov properties on the sphere

The expectation of a continuous ambient test descends through the compact
quotient by the column map, independently of the completion.
`Spherical.Driver.strong` uses grid approximation to pass to finite
stopping times. `Spherical.Driver.strong_transition` identifies the
resulting measure via characteristic functions.

## Global Berger heat density

For a fixed pair of sphere points, a Haar rotation puts both in the regular
chart almost surely. The same rotation works in a neighborhood of the pair.
The torus cocycle removes the principal argument discontinuity there.
The rotated densities describe the same frame-driven solution by left
multiplication. Uniqueness of densities gives equality almost everywhere,
and continuity with full support upgrades equality to every point of the
overlap. This yields `GlobalHeat.kernel` on all sphere pairs. The
`regular_formula` theorem identifies the original Fourier series where
defined. Theorems `mass`, `convolution` and `strong` use the density
relative to normalized volume. These results assume nonzero speed, positive
elapsed time and complex dimension at least two.

## Uniform convergence to spherical volume

Compactness gives a time-one lower bound $c$ strictly between zero and one.
In the convolution identity subtract $c$ from the first factor and one
from the second. The first factor now has mass $1-c$, giving a contraction
in the uniform norm. The time-one upper bound handles the fractional
remainder. In `GlobalHeat.mixing`, for a stopping time $T$, past event $A$
and Borel target $E$, the error in replacing
$P(A\cap\{Z_{T+t}\in E\})$ by $P(A)\sigma(E)$ is bounded by
$P(A)\sigma(E)Cq^k$ when $t\ge k+1$. The constants depend on the dimension
and nonzero Berger speed. No optimal rate is asserted.

## General winding-number disintegration in §5

`Yor.convert_law` converts a radial density $U$ relative to the uniform
simplex probability and a conditional angular density $V$ relative to
Lebesgue measure in radians to a joint density in turns. The Jacobian
is $(2\pi)^n$. The countably many cells in `Pinned.cell_law` give the
sphere density by summation (`Yor.image`). For any version $p$ of this
density, `Yor.formula` identifies the conditional atom at
$\varphi+2\pi k$ as $(2\pi)^n U(\lambda)V(\lambda,\varphi+2\pi k)/p(x)$
for volume-almost every $x$ with $p(x)>0$. The conditional law is supported
on the correct fiber by disintegration. Index translation allows every
choice of representatives on the same full-measure set. The all-ones
reference phase recovers the manuscript coordinates by `Yor.coordinates`.

## Euclidean winding integral in §5

`Planar.nonzero` transfers point avoidance to any individual complex Brownian
coordinate by equality of continuous path laws. For the one-form
$\operatorname{Im}(dZ/Z)$, `Planar.form_eq` gives the conjugate expression
in §5. For sufficiently fine partitions of a nonvanishing path, subtracting
the left sums from the lifted angle gives a sum of local errors.
After truncating the inverse radius and large relative increments,
reflection symmetry makes those errors conditionally centered. Their
orthogonality and the Gaussian fourth moment give convergence to zero in
probability. Compactness of each path segment removes the truncation.
Thus `Planar.winding` applies also in complex dimension one.

## Joint integral limits

`Planar.joint` combines the scalar estimates in Euclidean norm.
`Planar.limits` needs only convergence in probability of the uniform left
sums at each time. Uniqueness of the limit in probability lets one replace
the lifted angles in the inverse-clock and logarithmic limit theorems by
any such version.

## Conditioning on shrinking return sets

For a fixed event of the position history through $s<T$, the endpoint
law at $T$ restricted to the event has a density continuous on the
sphere by compactness, the global kernel and dominated convergence.
Averaging over shrinking sets gives the density at the initial point.
The same argument for the whole space gives a strictly positive
denominator. Their ratio equals the loop event probability by
`Doob.history_formula`. This yields setwise convergence on each
strictly shorter interval, including for ordinary metric balls.

## Uniform control at the terminal endpoint

Weight the ordinary motion on $[0,2t]$ by the heat density of a further
return in time $t$. The last half then has a reversal-invariant finite
measure by `Return.reversal`. The weight has positive lower and finite upper
bounds on the sphere. Reversal compares an event near the terminal point
to its counterpart near the midpoint. Restarting at the midpoint and using
compactness of the frame group bounds displacements uniformly over the
starting frame. The resulting estimate `Return.tail` tends to zero after
division by the probability of any positive-probability endpoint event.

**Closed interval return limit proved.** [Paths](../FlagAreas/Return/Paths.lean)
puts the position process on the space of continuous paths on $[0,T]$.
Stopping at $T-δ$ gives setwise convergence for each fixed $0<δ<T$.
For a closed set of paths, [Weak](../FlagAreas/Return/Weak.lean) bounds
its conditional probability by that of a closed neighborhood for the
stopped path plus the terminal oscillation probability. First let $δ$
decrease to zero, using uniform continuity of each pinned path and the
uniform tail bound. Then shrink the closed neighborhood and apply the
Portmanteau theorem. The conclusion concerns weak convergence on the
full interval. Exact return at $T$ can have probability zero under every
approximating law.

**Winding classes under near return.** [Sectors](../FlagAreas/Return/Sectors.lean)
uses the principal branch near a regular initial point to prove continuity
of each sector density there. Divide its average by the corresponding heat
density average to obtain the pointwise limit for every winding vector.
The coordinatewise minimum of these probabilities and the pinned weights
is dominated by the summable pinned weights. Its sum tends to one, proving
convergence in total variation for arbitrary shrinking endpoint sets.

**Analytic manifold structure on nested flags.** For a displacement $A$
from the identity frame set $q(A)=A+A^*A/2$. Then $q(A)+q(A)^*$
is exactly the defect $(1+A)^*(1+A)-1$. Since $Dq(0)$ is the identity,
[Straighten](../FlagAreas/Atlas/Straighten.lean) gives analytic inverse
coordinates near zero. For unitary $1+A$, the diagonal of $q(A)$ vanishes
precisely when the diagonal entries of $1+A$ are real.
[Align](../FlagAreas/Atlas/Align.lean) uses the projectors to choose phases
making these entries positive. [Slice](../FlagAreas/Atlas/Slice.lean)
checks both inverse identities. Translate by all frames and write the
transition maps using matrix multiplication, the local inverse and
phase normalization. [Manifold](../FlagAreas/Atlas/Manifold.lean) proves
analyticity on overlaps and registers the scoped manifold instance.

**Intrinsic tests proved equivalent.** [Tests](../FlagAreas/Atlas/Tests.lean)
restricts an ambient extension to the analytic section in each preferred
chart. Conversely the coordinate formula extends to an open neighborhood
in the real matrix space. Compose with the intrinsic function in coordinates
to obtain a local extension near each unitary frame. The allowed value at
each matrix is a singleton on the unitary group and the whole complex plane
elsewhere. Smooth selection by partition of unity for this convex constraint
gives a global $C^2$ extension. The two formulations of the martingale
problem therefore use exactly the same tests.

**Manifold differential and gradient.** [Dimension](../FlagAreas/Atlas/Dimension.lean)
uses real and imaginary skew directions indexed by ordered pairs of
distinct columns. The expansion formula proves that the coefficient map
is an isomorphism. [Velocity](../FlagAreas/Atlas/Velocity.lean) differentiates
the inverse chart at zero and obtains the inclusion of the horizontal
subspace. Consequently the manifold differential of each test is the
horizontal differential in its preferred frame. Transporting the gradient
through the tangent space identification gives its metric dual identity
and the weak Green formula on tangent spaces.

**Smooth Riemannian metric proved.** Write $P_j(U)=UE_{jj}U^*$.
[Projection](../FlagAreas/Riemann/Projection.lean) computes the sum of
traces of products of commutators with $E_{jj}$. For horizontal $X,Y$
it is $-2\operatorname{tr}(XY)$, so the real part divided by four is
the normal metric. [Derivative](../FlagAreas/Riemann/Derivative.lean)
identifies the conjugated commutators with the manifold derivatives of
the global line projectors. [Pair](../FlagAreas/Riemann/Pair.lean) sums
their pullbacks and uses the finite parameter coordinates to bound the
open unit ball in each tangent space. [Coordinates](../FlagAreas/Riemann/Coordinates.lean)
checks smoothness in bundle trivializations. [Metric](../FlagAreas/Riemann/Metric.lean)
constructs the Riemannian metric and the associated extended distance and
expresses the Green formula using the resulting inner products.

**Isometries and volume.** [Action](../FlagAreas/Riemann/Action.lean)
differentiates the equivariance of each projector under conjugation by
unitaries. Trace invariance gives equality of tangent pairings and hence
of path lengths. The inverse action gives the reverse distance bound.
[Volume](../FlagAreas/Riemann/Volume.lean) averages the action against
unitary Haar probability to identify every finite invariant measure.
In the other direction, the quotient law gives the same positive mass to
every ball of a given positive radius. This property determines the law.
For two candidate probabilities, integrate the indicator of pairs at
distance less than the radius with first point in a closed set. Swapping
the order bounds the mass of that set by the other probability of its
closed thickening. Let the radius tend to zero. This proves invariance
even under isometries not presented as unitary actions.

**Normalized Hausdorff volume proved.** For a Riemannian manifold without
boundary, [Upper](../FlagAreas/Riemann/Upper.lean) bounds the length of the
inverse image of a short segment by the segment length times a local
derivative bound. [Lower](../FlagAreas/Riemann/Lower.lean) controls the
chart on a small ball. Any two points in it can be joined by an almost
minimizing smooth path that stays within a larger ball of derivative
control. Integrate the derivative along that path. These two Lipschitz
bounds give [local finiteness and positivity](../FlagAreas/Riemann/Hausdorff.lean)
for Hausdorff measure in the model dimension. On flags, compactness
and unitary isometries then identify the [normalized measure](../FlagAreas/Riemann/Normalized.lean)
with the pushforward of Haar probability. This uses the metric definition
of normalized volume and requires no choice of density constant.

## Unitary geometry

The analytic frame charts, group operations and tangent basis are verified. The following sections cover the metric and projection.

## Frame metric

Smoothness and bi-invariance of the unitary metric are proved using the differential of matrix inclusion. The construction leaves the existing matrix topology in place.

## Differential of the flag projection

The Riemannian submersion property is verified in tangent spaces.

## Totally geodesic fibers

The matrix exponential solves the geodesic initial value problem for the induced half-trace metric, using ambient normal acceleration. The diagonal exponential preserves each line, proving the fiber assertion of §3.1.

## Geodesic trace

The projected off-diagonal exponentials are geodesics in the projector embedding. Their initial velocities span the tangent space orthonormally and give the geodesic trace formula for the generator in the global martingale problem.

## Intrinsic frame Brownian motion

The frame martingale problem now has a formulation by intrinsic tests and orthonormal geodesic traces. The extension theorem connects it to the verified matrix construction and uniqueness proof.

## Normalized volume under projection

Top-dimensional Hausdorff volumes for the two length metrics agree after normalization and pushforward. The projection is a contraction.

## Berger submersion

The row submersion at speed $\sqrt{2}$, its totally geodesic fibers, and the projection of unitary Brownian motion are proved. Sphere tangents here are vectors orthogonal to the position for the real Euclidean inner product.

## Smooth Berger metrics

The family of nondegenerate Berger metrics on the sphere is constructed using stereographic charts and the derivative of the ambient inclusion. Each speed gives its own metric bundle.

## Manifold row projection

The row submersion and fiber statements are now available directly with mathlib's manifold differential and Berger tangent inner product.

## Berger volume

Normalized Hausdorff volume is the same at every nonzero Berger speed. This identifies the reference measure in the sphere kernel with the probability volume of each metric.

## Intrinsic Berger Laplacian

The weak operator now quantifies over intrinsic sphere functions and uses manifold gradients and normalized Hausdorff measure. Uniqueness holds among all continuous functions on the sphere.

## Intrinsic Berger Brownian motion

Existence and uniqueness in path law for the intrinsic martingale problem work from arbitrary starting distributions. At speed $\sqrt{2}$ the row projection connects the two intrinsic Brownian problems directly.

## Intrinsic sphere heat kernel

The global density now acts on the sphere itself with its normalized metric volume, including the transition identity at stopping times.

## Positive Dirichlet shapes

The orthonormal Koornwinder family and polynomial reconstruction now cover the full parameter range of §2.2. The earlier heat expansion remains available for the application-specific shapes.

## Jacobi eigenfunctions for arbitrary shapes

Combine the degree filtration with symmetry under the Dirichlet probability. The shifted operator lowers the degree and all its lower-degree coefficients vanish by orthogonality. This proves the differential equation on the closed simplex.

## Finite Jacobi kernels

The multinomial average of the Dirichlet moment ratios converges to evaluation at the starting point. The coefficient recurrence and this limit identify the spectral multiplier as a product of falling and rising factorials.

## Jacobi series and positivity

For small shapes the first positive eigenvalue may fall below one. Rescaling time by twice the reciprocal of the smaller of one and the sum of the shapes gives the quadratic lower bound needed by the pure-death comparison theorem. The limit is strictly positive even on the boundary.

## Jacobi transition probabilities

Integrate the absolutely convergent degree series against any integrable test using the uniform spatial bound. Orthogonal projection gives the action on each block and then composition. Continuity in the shapes follows by recovering each block recursively from the multinomial kernels.

## Dirichlet measure in independent coordinates

The change of variables splits off the first coordinate and scales the remaining region by its complement. The Lebesgue Jacobian cancels the extra power from the remaining Dirichlet exponents. The proof includes the zero-dimensional base case and all positive shapes.

## Independent-coordinate Jacobi operator

Dropping the last coordinate kills the corresponding partial derivatives. In the reverse direction, reconstruct polynomials from the orthogonal family to prove the generator depends only on the restriction to the simplex.

## Hilbert basis

Polynomial reconstruction and the event approximation lemma prove the orthogonal complement of the Jacobi family is zero. This supplies completeness in real Dirichlet $L^2$ for every positive shape vector.

## Discrete Jacobi spectrum

Use the Hilbert basis to identify the graph tested against polynomials. The graph equals its adjoint and the closure of the finite eigenfunction graph. The inverse diagonal coefficients are uniformly bounded off the listed eigenvalues because the positive rates tend to infinity.

## Strong Jacobi semigroup

Use Parseval to evaluate the integral kernel on each square-integrable input. Match pointwise convergence to a subsequence of the Hilbert expansion. Dominated convergence of the difference quotients gives the full infinitesimal generator domain.

## Matrix time and Jacobi time

The general heat kernel recovers the shifted radial laws. The eigenvalues differ by a factor of two, and the normalization constants and Dirichlet probabilities agree term by term. The polynomial backward equation yields existence of the matrix-time moment laws on the entire closed simplex.

## Compact path laws

An arbitrary finite set of times can be handled by induction on its maximum. The filter of all finite sets simultaneously preserves the eigenfunction identities between every two times. The construction uses the full Borel space of raw paths.

## Jacobi process construction

On the compact simplex, modes determine finite measures. Their conditional expectations on the raw paths give the two-time law. The backward equations for squared and fourth-power increments then yield a continuous modification. The filtration is unchanged.

## Jacobi martingale problem and stopping times

1. Differentiate finite polynomial expansions on arbitrary past events and
   recover compensated martingales using compactness.
2. Solve the scalar eigenmode equations for any solution of the polynomial
   martingale problem. Use determination of finite measures and induction
   over ordered observation times to obtain path uniqueness.
3. Approximate a stopping time from above on countable grids. Pass bounded
   continuous eigenmode tests to the limit and recover the stopped kernel.

## Individual Jacobi faces

For shape $u_i\ge 1$ use $B_m(x)=\sum_{k=1}^m (1-x_i)^k/k$.
The generator is bounded above by the sum of the shapes, uniformly in $m$.
On $x_i\ge a>0$ the test is at most $1/a$, while at zero it exceeds or
equals $\log(m+1)$. Localize on the initial event $x_i\ge a$ and apply the
maximal inequality. Restart at countably many positive times tending to
zero and use fixed-time absolute continuity to allow arbitrary starts.

## Radial paths under the Fourier tilt

Use equality of conditional monomials to propagate finite event measures
through a time grid clipped at the tilt horizon. Compare with the Jacobi
process at twice the observation times. Pull the path functional through
this law identity and combine the likelihood formula with conditional
Gaussianity to evaluate the Fourier transform on radial events.

## Radial projection without a chart

Pull polynomial tests back along row weights. The radial chain rule works
even when an entry vanishes. Identify the generator on each eigenmode,
propagate conditional moments in the full filtration, and use the same
stopping argument at speed two. A prescribed initial row of weights
suffices for equality of path laws on finite horizons.

## Flag and Berger radial comparison

Calculate the Berger generator on polynomials of squared moduli by completing
a sphere point to a unitary frame. The result is independent of speed.
Use the common transition rule to propagate a shared initial distribution
through any finite observation grid, then extend to the whole process.

## Lagrangian flag embedding

Differentiate the column area forms on constant affine vector fields.
Pull the full Hermitian pairing back to horizontal matrices and use the
trace to show that the sum of its imaginary parts vanishes. For the
converse, test a matrix against the skew matrix obtained by multiplying
its Hermitian part by $i$. Use the intrinsic horizontal lift for the global
statement.

## Section determinant and total area

Differentiate the determinant at the identity by eliminating all nonidentity
permutations, then translate by a unitary frame. The section has real pivot
entries, so the trace gives the sum of the area forms. For the stochastic
identity use the zero horizontal generator of the determinant and the unit
norm of its values to get constancy. Apply the reconstruction and uniqueness
of the continuous lift of an argument.

## Radial pathwise uniqueness

Localize to paths with every mass bounded below by a threshold. Express
the event using a countable dense grid for adaptedness. Extend the square
root factors by clipping and estimate differences of the stopped sums
by the Brownian isometry and drift bounds. The weighted second moments
contract geometrically. Remove the threshold by compactness of each
positive path on a finite interval, then use continuity.

## Recover the radial process from its drivers

Iterate the localized mean square contraction in a smaller filtration.
At each fixed time pass to a subsequence on paths above the cutoff, then
let the cutoff tend to zero. Factor the resulting measurable versions
through the initial masses and the stopped upper-triangle paths. Use
dyadic times from the left to get simultaneous recovery without access
to future values.

## Separate the angular and radial drivers

On a product space, splice the upper triangle of the first Brownian
family with the remaining coordinates of the second. Verify the joint
increment law on past rectangles and extend it to the product filtration.
Equality of the laws of initial data and drivers then gives independence
of the two blocks, including the initial masses on the radial side.
Compose with the measurable radial solution map.

## Construct a strong radial solution

Complete the vector of square roots of initial masses to a measurable
unitary frame. Solve the horizontal equation, then rotate its Brownian
drivers to obtain a reference radial solution. Use the stopped solution
map to transfer the equation to the prescribed drivers. Recover continuity
by dyadic extension. Check positivity on every bounded interval by
countably many tests on a dense set.

## Identify the autonomous radial equation

Concatenate a uniform partition before a restart time with an arbitrary
mesh after it. Subtract the initial sums and condition the resulting
equation on a past event. Uniqueness in law compares each restarted
solution with a horizontal reference solution. Transfer its Jacobi
eigenfunction means, then apply the stopping theorem for these modes.

## Pass from finite horizons to the full radial path

For a fixed grid, the right side of the conditional Fourier identity is
unchanged as the observation horizon increases. Every finite cylinder
belongs to some such horizon. Extend equality of integrals over cylinders
to all events generated by the radial path, then identify the product
Gaussian law by simultaneous equality of characteristic functions.

## Recover the angular coordinates on the prescribed space

Combine the radial path and the lower-triangle paths into one observation.
Independence gives its joint law. Select subsequences of angular sums
at dyadic times and extend continuously using past observations. Transfer
all mesh limits by the common observation law. Uniqueness at dyadic
times and continuity give indistinguishability.

## Transfer angular limit laws to the strong system

Compare the joint path law with a reconstructed flag system. Push forward
at the terminal time for the scaled Cauchy limit. For conditional laws,
represent each covariance by a measurable limit of Riemann sums of the
stopped mass path. Transfer the resulting conditional Fourier identities
and identify the independent Gaussian increments.

## Restart strong angular solutions

Write each angular sum in terms of actual Brownian increments. Split an
appended mesh and condition the two stochastic equations on a past event.
Transfer the two-point expectation using equality of joint path laws and
then extend to the sigma algebra generated by the past and final masses.

## Identify the affine quadratic covariations

Apply the second-order two-point limit to products of cut-off chart
increments. Remove the cutoff on an entire compact time interval by
controlling the minimum of the pivot product. Combine real and imaginary
probes and identify the resulting densities using the affine generator
identities. Recover the horizontal lift on the original filtration to
return to intrinsic flags.

## Polar covariations

Proved the three blocks of the bracket matrix in §4.2 on the original
flag space. [Variation.pair_limit](../FlagAreas/Variation/Pair.lean) treats
products of two local increment functions. [Variation.angle_steps](../FlagAreas/Variation/Steps.lean)
identifies lifted angle increments. [Variation.flag_polar](../FlagAreas/Variation/Polar.lean)
transfers the limits through horizontal reconstruction.

## Nonsingularity of area covariances

Completed the strict positivity argument using the [sum over pairs](../FlagAreas/Variation/Kernel.lean),
[deterministic integration](../FlagAreas/Variation/Definite.lean) and
[nonconstant weights](../FlagAreas/Variation/Motion.lean). The latter holds
on every open time interval even from arbitrary starts.

## Lebesgue equivalence of the area increments

Proved conditional and unconditional equivalence for finite blocks on a strictly
increasing grid. [Variation.centered_equiv](../FlagAreas/Variation/Lebesgue.lean)
identifies a nonsingular centered Gaussian with the linear image of independent
standard normals. [Variation.joint_equiv](../FlagAreas/Variation/Joint.lean)
disintegrates null events and allows arbitrary measurable observations of the weights.

## Finite-dimensional extension of §§4.4–5

Completed joint convergence for every fixed grid. [Scaling.propagate](../FlagAreas/Scaling/Mode.lean)
solves the degree-zero Fourier equation multiplied by a bounded observation
of the past. [Scaling.Model.error_zero](../FlagAreas/Scaling/Deficit.lean)
controls removal of the weight at each moving endpoint, using dominated
convergence at time zero and Jacobi moment bounds at later times.
[Scaling.Model.split](../FlagAreas/Scaling/Factor.lean) factors off one
increment. [Scaling.Model.grid](../FlagAreas/Scaling/Grid.lean) iterates
this estimate and applies Lévy's theorem on the finite product.
The result transfers via [horizontal reconstruction](../FlagAreas/Scaling/Flag.lean)
and [equality of joint laws](../FlagAreas/Scaling/Strong.lean).

## Horizontal Laplacian in §4.1

[Unitary.horizontal_split](../FlagAreas/Unitary/Horizontal.lean) separates
the true column angle derivatives from the orthonormal geodesic trace.
The rescaling accounts for the factor two. Proved the lift identity,
intrinsic martingale characterization and path law uniqueness.
[HorizontalGreen](../FlagAreas/Unitary/HorizontalGreen.lean) includes
integration by parts, existence and vanishing connection integrals.

## Chart-free transport and pathwise uniqueness

[Transport.angle_zero](../FlagAreas/Transport/Overlap.lean) controls sums
of logarithmic overlap phases via their two derivatives.
[Gauge cancellation](../FlagAreas/Transport/Gauge.lean) removes all
intermediate phases. [Transport.pathwise](../FlagAreas/Transport/Convergence.lean)
uses the resulting convergence and a countable dense set of times.

The chart-free lift is now constructed from the global section.
[Selection](../FlagAreas/Transport/Selection.lean) takes almost sure
subsequences at dyadic times under a reference law, then extends from
the left. [Transfer](../FlagAreas/Transport/Transfer.lean) transports
path regularity and the compensated tests to the original filtration.
[Canonical](../FlagAreas/Transport/Canonical.lean) chooses the reference
law by mixing the identity-start matrix process over initial flags.

[Compensation](../FlagAreas/Transport/Compensation.lean) constructs adapted
versions from dyadic samples when continuity holds only almost surely.
[Rotation](../FlagAreas/Transport/Rotation.lean) freezes an initial random
torus element in compensated increments on each past event, preserving
both matrix problems. [Transport.exists_lift](../FlagAreas/Transport/Main.lean)
therefore covers arbitrary initial frames without independence assumptions.

[Vertical](../FlagAreas/Transport/Vertical.lean) subtracts the imaginary
part of each overlap from its local argument. Both derivatives of this
difference vanish along each skew direction at the diagonal.
[Factor](../FlagAreas/Transport/Factor.lean) compares two limits of the
same discrete transport. [Initial](../FlagAreas/Transport/Initial.lean)
uses stationary independent relative increments to retain the random
initial frame in the independence statement.
[Split](../FlagAreas/Transport/Split.lean) then reads the horizontal
path from the initial frame and flag history.

[Energy](../FlagAreas/Transport/Energy.lean) identifies half the squared
column distance with one minus the real part of the overlap.
[Estimate](../FlagAreas/Transport/Estimate.lean) bounds the accumulated
error between the imaginary part and local argument by an arbitrarily
small multiple of that energy on fine meshes. The
[converse](../FlagAreas/Transport/Criterion.lean) compares subsequences
with the unique lift. It needs no prior matrix equation.

[Mixed](../FlagAreas/Variation/Mixed.lean) combines a chart cutoff at both
endpoints of an affine increment with a cutoff at the left endpoint of
a local phase increment. [Cross](../FlagAreas/Variation/Cross.lean)
identifies the resulting directional product using the joint generator,
then recombines real and imaginary parts and passes to the original flags.

[Affine](../FlagAreas/Polar/Affine.lean) inverts the phase rotation of the
affine coefficients. [Coupled](../FlagAreas/Polar/Coupled.lean) localizes
the stochastic integral comparison and recombines complex coordinates.
[PairSum](../FlagAreas/Polar/PairSum.lean) rewrites both sums using the same
two increments per unordered pair. [Flag](../FlagAreas/Polar/Flag.lean)
eliminates the auxiliary frame in favor of observed flags and weights.

## Uniqueness for the standalone affine equation

**Complete in the chart.** [Section](../FlagAreas/Affine/Section.lean) extends
the positive-pivot section smoothly to the ambient affine space.
[Lift](../FlagAreas/Affine/Lift.lean) supplies a measurable frame representative
along any affine solution. [Local](../FlagAreas/Affine/Local.lean) uses local
cutoffs and patching to recover the full generator on phase-invariant tests.
Left translation preserves this class. [Move](../FlagAreas/Affine/Move.lean)
uses right equivariance of the generator and uniform consistency on pairs of
frames to derive the comparison equation for these translates.

[Compare](../FlagAreas/Affine/Compare.lean) identifies the laws of a column
of each rank-one projector using characteristic functions.
[Marginal](../FlagAreas/Affine/Marginal.lean) recovers the affine coordinates
by division at the pivot, which is positive on the lifted path.
[Law](../FlagAreas/Affine/Law.lean) proves uniqueness over all nonnegative
times for the affine coordinates and the original nested flags. The flag
process has a measurable version even when only chart measurability is given.
[Area](../FlagAreas/Affine/Area.lean) applies this uniqueness to the area
functional constructed below and transfers its limit to any affine solution
from a deterministic initial flag.

## Continuous area from the flag path

**Complete.** [Selection](../FlagAreas/PathArea/Selection.lean) chooses
subsequences of uniform sums converging almost surely at each dyadic time
for a reference horizontal solution. [Regular](../FlagAreas/PathArea/Regular.lean)
expresses uniform continuity on bounded dyadic grids as a measurable event.
Taking limits from below gives [a functional](../FlagAreas/PathArea/Functional.lean)
depending only on observations up to the evaluation time. It agrees with
the continuous winding path of the reference solution simultaneously at
all nonnegative times almost surely.

[Continuous](../FlagAreas/PathArea/Continuous.lean) transports regularity,
all partition limits and the scaled weak limit using only equality of the
projected laws. [continuous_flag_area](../FlagAreas/FlagArea.lean) starts
from an interior nested flag, chooses a representing frame and uses the
full unitary solution. This proves existence of a continuous modification.
Other versions specified only at each fixed time are equal almost surely
at each such time, without an assertion of indistinguishability.

## Review standard

Every milestone should build via `./verify.sh`, add its main declaration to
`Audit.lean`, and list any remaining mathematical hypotheses in the README.
Track the distinction between an operator identity, a theorem about solutions
of a martingale problem, and a theorem about the constructed Brownian motion.
Use no placeholders or new axioms to bridge these steps.
