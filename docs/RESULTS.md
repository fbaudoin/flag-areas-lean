# Guide to the formalized results

[Main theorem](../README.md) · [Proof plan](PLAN.md) · [Axiom audit](../Audit.lean)

For the revised manuscript, start with the [single Lean import](../FlagAreas/Manuscript.lean),
[13 numbered statements](STATEMENTS.md), [supporting statements](SUPPLEMENT.md)
and [comparison notes](REMAINING.md).

1. [Flag geometry and the normal metric](#flag-geometry-and-the-normal-metric)
2. [Matrix construction and strong solutions](#matrix-construction-and-strong-solutions)
3. [Global flag diffusion and reconstruction](#global-flag-diffusion-and-reconstruction)
4. [Generators and stochastic equations](#generators-and-stochastic-equations)
5. [Connection and stochastic areas](#connection-and-stochastic-areas)
6. [Radial laws and Jacobi expansions](#radial-laws-and-jacobi-expansions)
7. [Endpoint transforms and changes of measure](#endpoint-transforms-and-changes-of-measure)
8. [Berger and round sphere windings](#berger-and-round-sphere-windings)
9. [Spherical volume and heat kernel](#spherical-volume-and-heat-kernel)
10. [Winding numbers and pinned loops](#winding-numbers-and-pinned-loops)
11. [Euclidean Brownian motion and Spitzer limits](#euclidean-brownian-motion-and-spitzer-limits)
12. [Lemmas for the joint area limit](#lemmas-for-the-joint-area-limit)

## Flag geometry and the normal metric

**Flag geometry.** [Flags.lean](../FlagAreas/Geometry/Flags.lean) identifies
nested full flags with unitary frames modulo diagonal phases as sets.
[Torus.lean](../FlagAreas/Geometry/Torus.lean) gives a homeomorphism of the open
frame chart with its affine image times the torus. [Metric.lean](../FlagAreas/Geometry/Metric.lean)
proves orthonormality and expansion for the trace metric, its invariance
under conjugation, the column norm and horizontality identities, and
the algebraic Itô correction $-nU$. The matrix stochastic equations are described below.

**Dimension and tangent metric.** [Atlas.dimension](../FlagAreas/Atlas/Dimension.lean)
counts $n(n-1)$ real parameters and identifies the trace pairing in the
chart model with their dot product. [Atlas.differential](../FlagAreas/Atlas/Velocity.lean)
expresses mathlib’s manifold differential in the preferred frame as the
horizontal derivative. `Atlas.gradient_dual` and `Atlas.green` give the
gradient identity and integration by parts on tangent spaces.

**Smooth Riemannian metric.** [Riemann.normalMetric](../FlagAreas/Riemann/Metric.lean)
constructs a smooth positive definite metric on the tangent bundle.
For the ordered orthogonal projectors $P_j$ the formula is
$g(v,w)=\tfrac14\sum_j\operatorname{Re}\operatorname{tr}(dP_j(v)dP_j(w))$.
It agrees with the trace metric in centered coordinates. The scoped
`Riemann.flagRiemannian` instance uses the associated path length distance,
with the original quotient topology. `Riemann.integration_by_parts`
uses this metric and the pushforward of normalized Haar measure.

[Riemann.isometry](../FlagAreas/Riemann/Action.lean) proves that the
unitary action preserves tangent inner products, path lengths and distance.
[Riemann.volume_iff](../FlagAreas/Riemann/Volume.lean) characterizes the
quotient volume as the unique probability measure invariant under all
surjective isometries of this distance.

**Analytic manifold.** [Atlas.analytic](../FlagAreas/Atlas/Manifold.lean)
makes the space of nested flags a real analytic manifold modeled on the
real vector space of skew-Hermitian matrices with zero diagonal.
Every unitary frame gives a chart centered at its flag. The preferred chart
uses the representative chosen by `Normal.rep`. The topology is the one
induced by the ordered line projectors.

[Atlas.smooth_iff](../FlagAreas/Atlas/Tests.lean) identifies the intrinsic
$C^2$ complex-valued functions with exactly those admitting an ambient
$C^2$ extension after pullback to frames. `Atlas.problem_iff` restates the
global martingale problem using the intrinsic tests.

**Normal homogeneous Laplacian (§§2.1, 3.2).** [Normal/Gradient.lean](../FlagAreas/Normal/Gradient.lean)
constructs the unique horizontal gradient dual to the derivatives along
projected exponential curves in the trace metric. The integral of the
gradient pairing uses the pushforward of normalized unitary Haar measure.
[Normal/Unique.lean](../FlagAreas/Normal/Unique.lean) proves that for each
test $f$ there is exactly one continuous $L$ satisfying
$$
\int g L = -\int \langle\nabla g,\nabla f\rangle
$$
for all tests $g$. Here the tests are functions on nested flags whose
pullback to frames admits a $C^2$ ambient extension, and the pairing is
extended complex bilinearly. $L$ pulls back to twice the horizontal or
full matrix generator. This is a weak characterization using quotient
volume. [Riemann.normalized](../FlagAreas/Riemann/Normalized.lean)
identifies that volume with the normalized $n(n-1)$-dimensional Hausdorff
measure of the Riemannian distance. Its total mass before normalization
is positive and finite. `Riemann.green_hausdorff` gives the real-test Green
identity with this unnormalized measure as well.

`Projective.velocities` characterizes actual velocities of curves in the affine flag locus by the linearized orthogonality relations. `Projective.tangent_iff` gives their unique horizontal lifts. `Projective.isometry` identifies the trace metric with half the product Fubini–Study metric, including the normalization in the second remark after §3.2.

`Projective.column` proves the projective Brownian martingale problem for every column of an affine flag solution. `Projective.form` and `inverse_gram` identify the coefficient tensor of the mixed derivatives as the inverse Fubini–Study metric.

`Projective.dependent` proves that every pair of distinct projective columns is dependent at every strictly positive time for any global initial flag law. `Projective.full_support` gives full support of each row of squared moduli on the closed simplex.

### Analytic unitary group

[Unitary.Group](../FlagAreas/Unitary/Group.lean) gives the unitary frames a real analytic Lie group structure in their matrix topology. [Unitary.Tangent](../FlagAreas/Unitary/Tangent.lean) identifies the inclusion differential with left translation of a skew-Hermitian matrix. The model has real dimension $n^2$, and the half-trace metric is the Euclidean dot product in the paper’s noise basis.

### Bi-invariant metric

[Unitary.Metric](../FlagAreas/Unitary/Metric.lean) constructs the smooth Riemannian metric by pulling back the real Hilbert–Schmidt pairing divided by two along the matrix inclusion. [Unitary.Invariant](../FlagAreas/Unitary/Invariant.lean) proves that both left and right translations preserve the tangent inner product.

### Riemannian submersion to flags

[Unitary.Projection](../FlagAreas/Unitary/Projection.lean) computes the differential of the analytic map from frames to nested flags by differentiating each line projector. [Unitary.Kernel](../FlagAreas/Unitary/Kernel.lean) shows that the kernel consists exactly of diagonal skew-Hermitian directions in the moving frame. [Unitary.submersion](../FlagAreas/Unitary/Submersion.lean) proves surjectivity of the differential and preservation of inner products on the orthogonal complement of the kernel. The linear map `inverseH` gives the unique horizontal lift of each flag tangent vector.

### Frame geodesics and torus fibers

[Unitary.Geodesic](../FlagAreas/Unitary/Geodesic.lean) uses the normal-acceleration characterization for the induced metric. A twice differentiable frame curve with acceleration orthogonal to all tangent vectors has constant moving-frame velocity and is a matrix exponential. Conversely, every such exponential is geodesic. [Unitary.Fiber](../FlagAreas/Unitary/Fiber.lean) proves global existence and uniqueness for every initial tangent and shows that a geodesic with vertical initial tangent stays in its initial fiber at every real time.

### Geodesic formula for the flag generator

[Unitary.Projected](../FlagAreas/Unitary/Projected.lean) gives a geodesic through every tangent vector by projecting the exponential of its horizontal lift. The ambient acceleration of the tuple of line projectors is orthogonal to the embedded tangent space for the sum of trace pairings. [Unitary.Laplacian](../FlagAreas/Unitary/Laplacian.lean) proves that the off-diagonal directions give an orthonormal basis at each flag. For every smooth test, `geodesic_trace` identifies the weak Laplacian with the sum of second derivatives along those geodesics.

### Intrinsic Brownian motion on the unitary group

[Unitary.Tests](../FlagAreas/Unitary/Tests.lean) extends intrinsic $C^2$ tests to the matrix space by local charts and a smooth partition of unity. [Unitary.Problem](../FlagAreas/Unitary/Problem.lean) uses the geodesic trace in an orthonormal basis to define the intrinsic martingale problem. It proves equivalence with the matrix problem, existence from each initial frame and uniqueness in path law for a prescribed starting distribution when $n>0$. The trace Laplacian intertwines with the flag Laplacian under projection.

### Intrinsic horizontal Brownian motion

[Unitary.horizontal_split](../FlagAreas/Unitary/Horizontal.lean) gives
$\Delta_{\mathcal H}=\Delta_{U(n)}-2\sum_i\partial_{\theta_i}^2$.
The derivative uses actual rotations of one column through angle $\theta_i$.
The horizontal operator is the geodesic trace in the off-diagonal directions.
On a lifted intrinsic $C^2$ flag test it gives the pullback of the normal
flag Laplacian. Its [Green formula](../FlagAreas/Unitary/HorizontalGreen.lean)
holds for Haar probability and for Riemannian Hausdorff measure.

The intrinsic horizontal problem is equivalent to the horizontal matrix
problem. It has solutions from any frame in positive dimension and uniqueness
in path law given the initial distribution. The projection solves the normal
flag problem, and every weighted endpoint sum of the connection tends to zero
in probability as the mesh vanishes.

### Distance and volume of the projection

[Unitary.Contraction](../FlagAreas/Unitary/Contraction.lean) proves the Pythagorean identity for the horizontal and vertical components. Projection decreases path length and is one-Lipschitz for the Riemannian length distances. [Unitary.Volume](../FlagAreas/Unitary/Volume.lean) proves that normalized $n^2$-dimensional Hausdorff measure for the frame length distance is Haar probability. Its image under the projection is normalized $n(n-1)$-dimensional Hausdorff measure on flags. The length metric instances are local to preserve the ambient metric elsewhere.

### Row projection to the Berger sphere

[Hopf.Lift](../FlagAreas/Hopf/Lift.lean) proves that the row projection sends the orthogonal complement of its differential kernel isometrically onto the sphere tangent hyperplane for the Berger metric of speed $\sqrt{2}$. The horizontal lift is obtained by duality from the covariance identity. [Hopf.Fiber](../FlagAreas/Hopf/Fiber.lean) proves that the fixed-row fibers are totally geodesic. [Hopf.Brownian](../FlagAreas/Hopf/Brownian.lean) identifies the projected unitary geodesic generator and shows that any intrinsic unitary Brownian motion projects to the weak metric diffusion of §5.

### Smooth Berger metrics

[BergerMetric.Tangent](../FlagAreas/BergerMetric/Tangent.lean) identifies mathlib's tangent spaces on the real $(2n-1)$-sphere in complex Euclidean space with the real orthogonal hyperplanes used in the diffusion calculations. [BergerMetric.Metric](../FlagAreas/BergerMetric/Metric.lean) constructs a smooth Riemannian metric at every nonzero speed $b$. It scales the Hopf component by $1/b$ before taking the Euclidean inner product. The resulting inner product agrees with the form used for the weak Laplacian.

### Manifold differential of the sphere projection

[BergerMetric.Submersion](../FlagAreas/BergerMetric/Submersion.lean) proves that the analytic row map has surjective manifold differential. At speed $\sqrt{2}$ the differential preserves inner products on the orthogonal complement of its kernel, and the fibers are totally geodesic.

### Berger volume

[BergerMetric.Distance](../FlagAreas/BergerMetric/Distance.lean) proves that unitary rotations are isometries of the Riemannian length distance for every nonzero speed. [BergerMetric.Normalized](../FlagAreas/BergerMetric/Normalized.lean) proves that normalized $(2n-1)$-dimensional Hausdorff measure for that distance equals the normalized spherical measure used in §5, independently of speed. The proof uses transitivity and Haar averaging.

### Intrinsic Laplace–Beltrami operator on Berger spheres

[BergerMetric.Tests](../FlagAreas/BergerMetric/Tests.lean) extends intrinsic real $C^2$ tests using stereographic charts. [BergerMetric.Gradient](../FlagAreas/BergerMetric/Gradient.lean) lifts the explicit gradient to the sphere tangent space and proves its duality with the manifold differential. For every nonzero speed, [BergerMetric.exists_unique](../FlagAreas/BergerMetric/Unique.lean) proves that a unique continuous function satisfies the weak Laplace–Beltrami identity with these gradients and normalized Hausdorff volume. The function is twice the real diffusion generator applied to any ambient extension.

### Sphere-valued Brownian motion

[BergerMetric.Problem](../FlagAreas/BergerMetric/Problem.lean) defines the martingale problem on the sphere using intrinsic $C^2$ tests and the unique weak Laplacian. It proves equivalence to the ambient problem and uniqueness of the sphere-valued path law for a prescribed initial law. [BergerMetric.Start](../FlagAreas/BergerMetric/Start.lean) constructs such a solution from any initial probability for every nonzero speed, including starts on coordinate hyperplanes. At speed $\sqrt{2}$, the projection of any unitary Brownian motion is a solution.

### Intrinsic heat kernel

[BergerMetric.Kernel](../FlagAreas/BergerMetric/Kernel.lean) transfers strict positivity, symmetry, joint continuity in the two spatial variables, unit mass and convolution to the actual sphere with normalized Hausdorff volume. [BergerMetric.transition](../FlagAreas/BergerMetric/Strong.lean) proves that the density gives the transition law after every finite stopping time, on each event known at that time, for any intrinsic Brownian solution when $n\ge2$ and $b\ne0$.

### Full range of simplex Jacobi parameters

[SimplexJacobi.Integration](../FlagAreas/SimplexJacobi/Integration.lean) constructs the stick-breaking Dirichlet law for arbitrary positive shapes $a_j=\kappa_j+1/2$. [SimplexJacobi.Family](../FlagAreas/SimplexJacobi/Family.lean) verifies orthonormality and the product normalization constant throughout this range. [SimplexJacobi.Polynomial](../FlagAreas/SimplexJacobi/Polynomial.lean) proves finite reconstruction of polynomials on the closed simplex.

**Area forms and the Lagrangian embedding.**
[Kahler.lean](../FlagAreas/Projective/Kahler.lean) evaluates the exterior derivative
on constant chart vector fields and gives $d\alpha_j=2\omega_j$ for the
Fubini–Study form. [Lagrangian.lean](../FlagAreas/Projective/Lagrangian.lean)
proves that the sum vanishes on the flag and identifies the symplectic
orthogonal with the flag tangent space. [Global.lean](../FlagAreas/Projective/Global.lean)
proves the latter identity at every flag using orthogonal representatives
of projective tangent vectors. It relates them to the derivatives of the
line projectors and to the affine Hermitian pairing.

## Matrix construction and strong solutions

**Construction.** [Fourth.modification](../FlagAreas/Construction/Modification.lean)
constructs a version continuous on the nonnegative half-line from the bound
$\mathbb E[d(X_s,X_t)^4]\le C(t-s)^2$ in a complete separable metric space.
[Limit](../FlagAreas/Construction/Limit.lean) constructs a limiting law for finite
walks on a compact metric space. Lean proves the prescribed initial value and
the fourth-moment bound from two uniform one-step estimates. [Compensation](../FlagAreas/Construction/Compensation.lean) proves that the
compensated increments have mean zero against continuous tests of the past
when the rescaled one-step generator converges uniformly. [Limit.complex_test](../FlagAreas/Construction/Complex.lean) extends this
identity to the filtration of past events and gives the localized martingale
test for complex observables. [FrameControl](../FlagAreas/Construction/FrameControl.lean)
verifies the estimates for symmetric exponential jumps using a smooth
squared distance that dominates squared operator distance.

The [matrix martingale problem](../FlagAreas/MatrixProblem.lean) tests
globally $C^2$ complex functions of matrix entries with generator
$\frac12\sum_H \frac{d^2}{ds^2}\big|_{s=0} F(U\exp(sH))$.
[Solution.lean](../FlagAreas/Construction/Solution.lean) constructs such a
process for any array of skew-Hermitian directions.
[Uniqueness.law](../FlagAreas/Uniqueness/Cylinder.lean) proves that, for
fixed directions and $n>0$, any two continuous adapted solutions with
the same initial distribution have the same law of all matrix entries
on the product σ-algebra over nonnegative times.

**Equality of the projected laws.** [Symmetry.projected_law](../FlagAreas/Symmetry/FlagLaw.lean)
allows either choice of directions for each solution. Equality of the initial
flag distributions implies equality of the entire projected path laws.
The proof uses the quotient σ-algebra on nested flags and allows initial
frames outside the affine chart.

**Skew-Hermitian Brownian driver.** [Algebra/Bracket.lean](../FlagAreas/Algebra/Bracket.lean)
proves both complex covariations in §3.1, including cross terms between
distinct entries. [Algebra/Matrix.lean](../FlagAreas/Algebra/Matrix.lean)
proves convergence in probability in matrix operator norm of the
left and symmetric sums for the Itô and Stratonovich equations.

`Strong.pathwise` proves pathwise uniqueness for the matrix Itô equation. Two continuous adapted frames with the same initial value and the same Brownian drivers agree almost surely at every nonnegative time. The proof allows zero variance on any axis and needs no driver recovery hypothesis.

`Strong.solution_map` recovers the frame at every time from the initial frame and stopped driving path via measurable functions. The equality holds simultaneously for all nonnegative times on one event of probability one.

`Strong.full` and `Strong.horizontal` give strong existence and pathwise uniqueness in positive dimension on a prescribed filtered probability space. Supply Brownian drivers with the indicated rates and any initial frame measurable at time zero. The resulting solution recovers those same drivers by the two-point sums.

`Strong.iff_ito` proves the converse characterization on the original filtration. A continuous adapted frame solves the matrix martingale problem exactly when it satisfies the Itô equation for some Brownian drivers with the specified rates. `Strong.converse` also recovers the given drivers.

`Strong.flow` restarts a matrix solution at time s by left multiplication of the identity-started solution driven by the future noise. `Strong.increments` proves stationary independent increments jointly for the multiplicative frame increments and additive Brownian increments, as a law on entire future paths.

`Strong.stopping` extends the joint increment law to any finite stopping time. It covers the whole subsequent path of the matrix increment and the driving noise, conditionally on every event known at the stopping time.

## Global flag diffusion and reconstruction

**Global flag diffusion.** [Normal/Topology.lean](../FlagAreas/Normal/Topology.lean)
realizes the compact quotient by ordered line projectors. Its Borel
σ-algebra is the quotient σ-algebra. [Normal/Problem.lean](../FlagAreas/Normal/Problem.lean)
defines continuous adapted flag diffusion by the martingale tests for
half the weak Laplace operator. Both matrix projections solve this problem.
[Normal/Global.lean](../FlagAreas/Normal/Global.lean) gives existence and
uniqueness in path law from every deterministic flag for $n\ge 2$.

[Normal/Transition.lean](../FlagAreas/Normal/Transition.lean) gives the Markov
property at deterministic times. Given the past up to $s$, the law at
$t\ge s$ is obtained by acting on the current flag with an independent
unitary motion run for $t-s$ from the identity.
[Normal/Law.lean](../FlagAreas/Normal/Law.lean) proves uniqueness in path law
for **arbitrary initial distributions** when $n\ge 1$.

[Normal/Start.lean](../FlagAreas/Normal/Start.lean) constructs such a
solution for every initial distribution using an independent unitary path.
[Normal/Stationary.lean](../FlagAreas/Normal/Stationary.lean) shows that the
normalized quotient volume is invariant at every time.

[Normal/Feller.lean](../FlagAreas/Normal/Feller.lean) gives a Feller
semigroup with joint continuity in time and starting flag.
[Normal/Strong.lean](../FlagAreas/Normal/Strong.lean) proves the strong
Markov transition identity for every finite stopping time and every
event known by that time. The time need not be bounded.

[Normal/Balance.lean](../FlagAreas/Normal/Balance.lean) proves detailed
balance and equality in law of a stationary pair of observations with
the swapped pair.

[Normal/Reversal.lean](../FlagAreas/Normal/Reversal.lean) extends this
symmetry to the whole stationary path on every fixed interval $[0,T]$.
Both paths use constant continuation after $T$.

[Normal/Chart.lean](../FlagAreas/Normal/Chart.lean) derives non-exit and
the explicit affine martingale problem for every such diffusion started
in the chart. The theorem `Normal.area_limit` gives a continuous adapted
area, all partition limits and the joint Cauchy limit with no assumption
of a matrix lift or of chart non-exit.

[Normal/Uniform.lean](../FlagAreas/Normal/Uniform.lean) identifies each row
of pivot weights under normalized quotient volume with the uniform
Dirichlet law. [Normal/Typical.lean](../FlagAreas/Normal/Typical.lean) proves
non-exit for any random start almost surely in the chosen chart.
For stationary starts all pivot charts hold simultaneously at every
nonnegative time almost surely.

**Entrance from the boundary.** [Normal/Entrance.lean](../FlagAreas/Normal/Entrance.lean)
proves that every global solution, with any initial distribution, belongs
to all pivot charts simultaneously at **every strictly positive time**
almost surely. Restarting at any fixed positive time gives each affine
martingale problem. This does not assign chart coordinates or areas at
a singular starting flag.

[Mixture/Frame.lean](../FlagAreas/Mixture/Frame.lean) starts a matrix motion
with any independent random frame by left multiplication, preserving
the martingale problem for the same family of directions.

**Random-start area limit.** [Mixture/Area.lean](../FlagAreas/Mixture/Area.lean)
proves the same simultaneous partition limits and joint Cauchy limit for
every affine solution, with any initial distribution in the chart. For an
arbitrary global solution, `Mixture.delayed_area` starts the area at any
fixed positive time, including when the original flag lies on the boundary.

[Immersion/Transport.lean](../FlagAreas/Immersion/Transport.lean) transfers
martingales given by measurable functions of the observed flag past
between global solutions with the same initial law, even on different
filtered probability spaces.

**Horizontal reconstruction.** [Immersion/Reconstruct.lean](../FlagAreas/Immersion/Reconstruct.lean)
starts with any global diffusion whose initial flag is almost surely in
the chart. The positive-pivot section rotated by the stochastic areas
solves the horizontal matrix martingale problem on the original filtered
probability space and projects back to the given diffusion.

**Conditional areas for random starts.** [Immersion/Gaussian.lean](../FlagAreas/Immersion/Gaussian.lean)
proves the conditional Gaussian law and conditional independence of
increments given the weight history for every such global diffusion.
Any measurable, almost surely continuous version of the left endpoint
area limit has these laws.

**Simultaneous realization.** [Immersion/System.lean](../FlagAreas/Immersion/System.lean)
constructs the horizontal lift, Brownian drivers, Itô and Stratonovich
equations, joint generator, Gaussian laws and Cauchy limit on the given
filtered probability space. Use `realize` from a random start in the
chart or `realize_after` from an arbitrary initial distribution with
a fixed positive delay before accumulating area.

**Uniqueness for the affine equation.** [Affine.flag_law](../FlagAreas/Affine/Law.lean)
proves that any two solutions of the affine martingale problem with the same
initial chart distribution have identical path laws on nested flags.
The definition requires the path to stay in the chart almost surely.
[Affine.area_limit](../FlagAreas/Affine/Area.lean) gives a continuous adapted
area, all partition limits and the joint Cauchy limit for any such solution
starting from a fixed flag when $n\ge 2$. The quotient metric and the weak Laplace
operator are described below.

**Continuous area from either lift.** [PathArea/Continuous](../FlagAreas/PathArea/Continuous.lean)
proves `continuous_area_limit` for every full or horizontal matrix solution
starting over the prescribed flag. The initial column phases may be random.
The same measurable function of past flags works for both lifts. It agrees
with the continuous winding process of a horizontal reference solution and
gives a continuous modification of the fixed-time area variables of a full
unitary solution. [Existence](../FlagAreas/Existence.lean) also exposes the frame
and its matrix martingale problem for either choice of directions.

### Chart-free parallel transport

[Transport.predict](../FlagAreas/Transport/Discrete.lean) starts with the
initial frame and observes the nested flag at the partition times. At each
step it rotates each new column so its overlap with the preceding column
is real and positive whenever that overlap is nonzero. Intermediate choices
of phases cancel. The [measurable section](../FlagAreas/Transport/Section.lean)
uses the first nonzero pivot separately in each column.

[Transport.limit](../FlagAreas/Transport/Convergence.lean) proves convergence
in probability to the horizontal frame for any deterministic vanishing
mesh, including singular initial flags. Consequently two horizontal
solutions with the same initial frame and flags at each fixed time are
indistinguishable. Their filtrations can differ.

### Global lift on the given probability space

[Transport.canonical](../FlagAreas/Transport/Canonical.lean) starts a horizontal
frame over any solution of the global flag problem from the measurable
representative of its initial flag. Its projection agrees with the given
path simultaneously at every nonnegative time almost surely. The construction
uses only the observed past, even when the initial law charges chart boundaries.

[Transport.exists_lift](../FlagAreas/Transport/Main.lean) allows **any**
initial frame measurable at time zero over the given flag. The lift solves
the intrinsic horizontal martingale problem and is unique up to
indistinguishability, even across filtrations on the same space. For every
deterministic vanishing mesh the transport converges in probability, every
fixed weighted endpoint sum of the connection tends to zero, and the
determinant stays equal to the initial determinant.

### Independent vertical Brownian motion

For $n\ge2$, [Transport.split](../FlagAreas/Transport/Split.lean) factors
any intrinsic unitary Brownian motion on its own probability space as
$U_t=V_t\operatorname{diag}(\exp(i\sqrt{2}B_{jj}(t)))$ simultaneously for
all $t\ge0$ almost surely. Here $V$ is the unique horizontal lift of the
projected flags starting at $U_0$. The entire frame path $V$, including
its initial value, is independent of the diagonal Brownian paths.

### Two tests for horizontality (§4.2)

[Transport.criterion](../FlagAreas/Transport/Criterion.lean) characterizes
the horizontal martingale problem for a continuous adapted frame.
Its projection must solve the global flag problem, the connection sums
must tend to zero and the column quadratic variations must exist in
probability. Uniform partitions suffice for these checks. Lean then
proves that the sum of squared Euclidean increments in each column
converges to $2(n-1)t$ on every vanishing mesh. The alternative
`logarithmic_criterion` only requires the projection and vanishing
sums of local overlap arguments.

### Mixed affine and area covariation (§4.2)

[Variation.flag_cross](../FlagAreas/Variation/Cross.lean) gives convergence
in probability of complex affine increments multiplied by area increments
and summed along any deterministic vanishing mesh. For row $k$ away
from the pivot, column $m$ and area $j$, the limiting integral has density
$-i(1+|w_j|^2)w_{kj}$ if $m=j$ and $i(w_{kj}-w_{km})$ otherwise.
The proof applies to any almost surely continuous area version from a
random start in the chart.

### Common Brownian drivers for the cylindrical equations (§4.2)

[Polar.coupled](../FlagAreas/Polar/Flag.lean) starts with a global flag
diffusion, almost surely in the pivot chart at time zero, and an adapted
continuous version of the stochastic areas. On the given filtration one
Brownian family drives both equations. For $i\ne j$ put
$R_{ij}=\sqrt{\lambda_i/\lambda_j}$. The left endpoint sums for

$$
dw_{kj}=\sum_{i\ne j}(w_{ki}-w_{kj})R_{ij}(d\gamma_{ij}+i\,d\xi_{ij}),
\qquad d\theta_j=\sum_{i\ne j} R_{ij}\,d\xi_{ij}
$$

converge in probability at each fixed time on every vanishing mesh.
The real drivers are antisymmetric and the imaginary drivers are
symmetric. There is one independent real and one independent imaginary
Brownian driver per unordered pair.

## Generators and stochastic equations

**Affine generator.** [AffineNoise.lean](../FlagAreas/Geometry/AffineNoise.lean)
computes the zero coordinate drift and the three complex bracket coefficients.
[AffineGenerator.lean](../FlagAreas/Geometry/AffineGenerator.lean) contracts
these with the real Hessian in Wirtinger coordinates and obtains the paper's
$\Delta/2$ for both bases. [AffineExtension.lean](../FlagAreas/Geometry/AffineExtension.lean)
extends compactly supported tests using a cutoff on the product of pivot
entries. This connects the local formula to the global matrix problem.

**Recovering the driving noise.** [Driver/Noise.lean](../FlagAreas/Driver/Noise.lean)
constructs adapted limits of trace coordinates of $U_s^*U_t-I$ summed
over deterministic partitions. For any solution with skew-Hermitian
directions, `Developed.characteristic` computes their joint increment
characteristic function on every past event. In the full unitary basis
the exponent is $-(t-s)\sum_{ij} u_{ij}^2/2$.

[Driver/Continuity.lean](../FlagAreas/Driver/Continuity.lean) proves that
these limits admit continuous adapted versions starting from zero.
For either basis, the joint law of their increments restricted to a past
event equals the probability of the event times a product of centered
Gaussian laws. Each active coordinate has variance $t-s$. Diagonal
coordinates in the horizontal model are identically zero almost surely.

[Driver/Weight.lean](../FlagAreas/Driver/Weight.lean) proves convergence
of Itô sums with smooth matrix coefficients against these drivers.
[Driver/FiniteVariation.lean](../FlagAreas/Driver/FiniteVariation.lean)
identifies sums of smooth increments with zero first derivatives in
the noise directions as ordinary integrals of their second-order drift.

**Matrix Itô equations (§3.1).** [Driver/Matrix.lean](../FlagAreas/Driver/Matrix.lean)
recovers the equation $dU=U\,dA-aU\,dt$ for every solution of either
matrix problem. Here $A$ is the sum of the basis directions times
the reconstructed drivers and $a=n$ for the full basis or $n-1$ for
the horizontal basis. The equation holds after every real linear test
of the matrix, with convergence in probability of left sums at each
fixed time. [Driver/Existence.lean](../FlagAreas/Driver/Existence.lean)
constructs weak solutions from deterministic frames. `Driver.projected`
gives the joint area limit for the full equation. `gaussian_flag_sde`
gives the horizontal equation, reconstruction of its frame from the
flag and areas, and the conditional laws on the same probability space.

**Matrix Stratonovich equation (§3.1).** [Stratonovich/Matrix.lean](../FlagAreas/Stratonovich/Matrix.lean)
proves $dU=U\circ dA$ via symmetric endpoint sums on every deterministic
mesh sequence, for both full and horizontal solutions. The theorem
`Stratonovich.projected` constructs the full unitary motion satisfying
both equations and proves the joint area limit for its projection.
[Bracket](../FlagAreas/Stratonovich/Bracket.lean) gives quadratic covariation
for smooth two-point integrals and identifies the standard Brownian
brackets of the full family.

**Affine SDE (§3.2).** [Driver/Ratios.lean](../FlagAreas/Driver/Ratios.lean)
proves `Solution.affine` for both matrix models from a deterministic
interior frame with $n\ge2$. The Itô coefficient of driver $(i,l)$ in
coordinate $(k,j)$ is
$((U D_{il})_{kj}-w_{kj}(U D_{il})_{rj})/U_{rj}$, where $D_{il}$ is
the full trace basis direction. The drift is zero. The same drivers
appear in the frame and affine equations.

**Predictable rotations.** [Rotate/Rows.lean](../FlagAreas/Rotate/Rows.lean)
constructs stochastic integrals of locally smooth rows of coefficients
against the matrix drivers. If the variance rate is constant in the
chart, each increment has the corresponding centered Gaussian law
independently of the past, as expressed by `Regular.characteristic`.

[Rotate/Family.lean](../FlagAreas/Rotate/Family.lean) treats all rows
jointly. A rotation preserving the prescribed variance form gives a
continuous adapted Brownian family with the target rates, including
degenerate rates. [Rotate/Transfer.lean](../FlagAreas/Rotate/Transfer.lean)
transfers stochastic integral identities to the rotated drivers.

**Radial SDE (§3.3).** [Polar/Radial.lean](../FlagAreas/Polar/Radial.lean)
constructs the pairwise Brownian drivers by rotating each off-diagonal
plane through the difference of the two pivot arguments. The upper
triangle drives the radial coordinates. At each unordered pair $(i,j)$
with $i<j$, the coefficient is $2\sqrt{Y_iY_j}$ at $j$ and its negative
at $i$. The drift of $Y_j$ is $2(1-nY_j)$. The proof works in either
model on trajectories staying inside the chart.

**Angular SDE (§4.2).** [Polar/Angular.lean](../FlagAreas/Polar/Angular.lean)
uses the lower triangle of the same Brownian family for the angular
increments. At a pair $i<j$, the coefficient of the lower driver
is $\sqrt{Y_i/Y_j}$ at $j$ and $\sqrt{Y_j/Y_i}$ at $i$. The full
unitary model also has a diagonal term of size $\sqrt{2}$. The
horizontal model has zero diagonal variance. `polar_flag_sde` realizes
both pairwise equations together with the matrix and affine equations,
conditional Gaussian laws and joint limit.

**From unitary frames.** [`MatrixProblem.nonexit`](../FlagAreas/MatrixProblem.lean)
proves that a continuous frame satisfying the horizontal or full matrix
martingale problem stays in the chart almost surely from an interior start.
This uses global smooth tests and requires no lifted angles.

[`horizontal_squares` and `unitary_squares`](../FlagAreas/SquaresProblem.lean)
compute the joint generators by twice differentiating along $U\exp(tH)$
with local angle increments $\mathrm{Im}\log(z(t)/z(0))$.
[`squares_limit`](../FlagAreas/SquaresProblem.lean) deduces the Cauchy limit
for the lifted sum-of-squares martingale problem. [LiftProcess.lean](../FlagAreas/LiftProcess.lean)
constructs the continuous adapted angle increments from the entries of
an adapted frame and proves their phase identity. [MatrixTransfer.lean](../FlagAreas/MatrixTransfer.lean)
derives the lifted expectation equations from global matrix tests.

**Passing between charts.** [`chart_dynkin`](../FlagAreas/Patching/Glue.lean)
proves the differential expectation identity for a bounded test that
agrees locally, including its drift, with global martingale tests. The
state selecting each chart must be continuous and adapted.
[`chart_test`](../FlagAreas/Patching/Version.lean) gives the martingale
statement when both the test and drift are adapted.

**Pairwise drivers.** [`area_limit_of_edges`](../FlagAreas/EdgeProblem.lean)
starts from the Itô martingale problem for the two real noises on each
unordered pair and assumes unit radial mass. Lean computes the covariance
blocks, proves non-exit using only radial tests, and then identifies the
joint generator. The constructed horizontal solution also satisfies the pairwise
stochastic integral equations by `polar_flag_sde`.

**Affine quadratic covariations.** [Variation/Flag.lean](../FlagAreas/Variation/Flag.lean)
proves all three complex bracket identities of §3 as limits in probability
of products of actual coordinate increments along every deterministic mesh
sequence. The densities are twice the mixed, pure and conjugate pure
coefficients of the affine generator. The result holds on the original
flag space for any random start in the chart, or after a positive delay
for an arbitrary initial law.

### Brackets of weights and stochastic areas

[Variation.flag_polar](../FlagAreas/Variation/Polar.lean) applies to a global
flag diffusion with its initial law in the chart and any almost surely continuous
version of the stochastic areas. For each fixed horizon, sums of products of
increments over any deterministic vanishing mesh converge in probability to
the time integrals of these rates, with $x$ the vector of weights.

| Pair | Rate |
| --- | --- |
| $x_j,x_k$ | $4x_j(\delta_{jk}-x_k)$ |
| $x_j,A_k$ | $0$ |
| $A_j,A_k$ | $(1-x_j)/x_j$ if $j=k$, and $1$ otherwise |

The frame theorem `Variation.polar` includes the additional angular rate
$2B_{jk}$ of the row model. The proof uses a continuous log lift on each
path to identify every local argument step simultaneously on fine meshes.

### Strict positivity on every time interval

[Variation.flag_definite](../FlagAreas/Variation/Motion.lean) proves that,
almost surely, every interval of positive length has positive definite
integrated area covariance, for $n\ge 2$ and an initial law in the chart.
This also covers $n=2$, when the instantaneous matrix is singular.
[Variation.null_unique](../FlagAreas/Variation/Kernel.lean) shows that a
nonzero null vector fixes the weights in proportion to its absolute
coordinates. The radial bracket excludes constancy on a countable family
of rational intervals. This gives one event for all directions and intervals.

### Null sets of area increments

[Variation.conditional_equiv](../FlagAreas/Variation/Joint.lean) upgrades the
conditional Gaussian law given all weights. On any fixed strictly increasing
time grid, the joint conditional law of the area increments is equivalent to
Lebesgue measure almost surely. This uses the
[finite-dimensional Gaussian comparison](../FlagAreas/Variation/Lebesgue.lean)
via the invertible covariance square root.

`Variation.flag_joint` proves that if $F$ is any measurable observation
of the entire weight path, then the joint law of $F$ and the area increments
has exactly the same null sets as the product of the law of $F$ and Lebesgue
measure. The area increments themselves have this property by
`Variation.increments_equiv`. These results assume $n\ge 2$, a start
almost surely in the chart and a measurable, almost surely continuous area version.

## Connection and stochastic areas

**Connection form.** [Bundle](../FlagAreas/Bundle/Vertical.lean) proves
the covering property and period lattice of the cylindrical coordinates,
the three connection identities of §4.1, the vertical metric and the
decomposition of the connection in an affine chart.

**Connection integral.** [Bundle/Split.lean](../FlagAreas/Bundle/Split.lean)
identifies the pivot winding of a full unitary solution with the sum
of its flag area and $\sqrt{2}$ times the diagonal Brownian driver,
almost surely at all nonnegative times. The connection integral of a
horizontal solution vanishes.

**Independence of the vertical Brownian motion.** [Bundle/Rotate.lean](../FlagAreas/Bundle/Rotate.lean)
proves that the whole diagonal driver process is independent of the
whole flag path for any full unitary solution when $n\ge2$. The
initial distribution is unrestricted.

**Horizontal area.** [Area/Partitions.lean](../FlagAreas/Area/Partitions.lean)
specializes the result to horizontal frames in `horizontal_partition_limit`.
At each fixed $T\ge0$, the left-endpoint sums in §4.1 converge in
probability, coordinate by coordinate, to the continuous changes in
argument of the entries in row $r$. Thus an area process exists and
every version defined by these sums satisfies the joint Cauchy limit.
The sums depend only on the flags.
Both the horizontal and full unitary statements work along any
deterministic sequence of partitions of $[0,T]$ whose mesh tends
to zero. They need not be nested. [Overlay.lean](../FlagAreas/Area/Overlay.lean)
constructs a common refinement by clipping the points of each partition
to the intervals of the other.

**Itô and Stratonovich sums.** `horizontal_endpoint_area` allows any
fixed real weight $a$ on the right endpoint and $1-a$ on the left.
In particular, `ito_iff_symmetric` proves that left sums and trapezoidal
sums define exactly the same area processes under these hypotheses.
[Symmetry.lean](../FlagAreas/Area/Symmetry.lean) proves the corresponding
identity for the full unitary projection by cancelling vertical rotations.

[Area/Sums.lean](../FlagAreas/Area/Sums.lean) rewrites a single step using
the inner product of successive unit columns. After a smooth cutoff, the
difference between that step and the angle increment has zero first
derivative along horizontal directions and zero total generator on the
diagonal. [Area/Tagged.lean](../FlagAreas/Area/Tagged.lean) controls
the second moment of the stopped cumulative error. Almost sure non-exit
allows removal of the cutoff.

**Area from a full unitary frame.** [Area/Unitary.lean](../FlagAreas/Area/Unitary.lean)
proves `unitary_flag_area_limit` for any process given by the uniform
left sums of the projected flag. [Existence.lean](../FlagAreas/Area/Existence.lean)
proves `unitary_area_exists_limit`, which constructs a version measurable at
each fixed time from the full unitary martingale problem. It compares
two uniform grids on a common refinement and proves that the difference
of their sums vanishes in probability as both grids become fine.
[Vertical.lean](../FlagAreas/Area/Vertical.lean) isolates the diagonal
phase rotations. Their contribution to the stopped second moment of
the rescaled error is bounded asymptotically by $2/t$ per coordinate.
The difference between area and winding divided by time vanishes in
probability, so Slutsky's theorem transfers the joint weak limit.

**Frame windings.** [MatrixLimit.lean](../FlagAreas/MatrixLimit.lean) proves
`horizontal_matrix_limit` and `unitary_matrix_limit`. Let $U$ be a
continuous adapted unitary frame starting at a deterministic frame with
no zero entries in row $r$. Assume the global matrix martingale problem
for the horizontal or full trace basis. Lean constructs the continuous
changes in argument of $U_{rj}$ starting at zero. Their joint law after
division by time converges to the product Cauchy law above. The statement
requires no hypotheses about an additional angle process, non-exit,
or a polar Itô formula.

**Horizontal lift and joint generator (§4.2).** [`Joint.flag_area`](../FlagAreas/Joint/Tests.lean)
constructs a horizontal matrix diffusion from any interior flag. Almost surely,
at every nonnegative time, multiplying the positive-pivot section by the
diagonal phases of the area recovers the matrix. The same flag and area
solve the joint martingale problem for compactly supported $C^2$ tests.
[`Joint.generator_eq`](../FlagAreas/Joint/Generator.lean) splits the operator
into the affine generator, the angular half-trace and the mixed derivatives.
[`Joint.mixed_wirtinger`](../FlagAreas/Joint/Generator.lean) expresses the latter
in complex coordinates.

**Radial damping (§4.2).** [Gaussian/Model](../FlagAreas/Gaussian/Model.lean)
proves that the angular Fourier factor and the exponential of minus half
the integrated angular variance give the same triangular evolution on
tilted monomials. [Evolution](../FlagAreas/Gaussian/Evolution.lean) propagates
agreement of these moments on any event known at the starting time.
[History](../FlagAreas/Gaussian/History.lean) extends the identities to the
entire radial history. [Law](../FlagAreas/Gaussian/Law.lean) identifies
mathlib’s regular conditional distribution, its mean and covariance form.
[Mesh](../FlagAreas/Gaussian/Mesh.lean) extends the Fourier identity to
successive increments with separate frequencies. [JointLaw](../FlagAreas/Gaussian/JointLaw.lean)
identifies the conditional product measure given the radial history through
any later finite horizon. This also applies to [Berger windings](../FlagAreas/Winding/Independent.lean)
at every speed.

**Determinant phase.** [Determinant.lean](../FlagAreas/Projective/Determinant.lean)
proves the logarithmic derivative formula for the sum of the chart forms.
[Special.lean](../FlagAreas/Projective/Special.lean) proves conservation of
determinant for horizontal matrix diffusions with arbitrary starting law.
[Sum.lean](../FlagAreas/Projective/Sum.lean) shows that the sum of the stochastic
areas of any global flag diffusion starting in the chart is the continuous
argument increment of the ratio of the initial to current section determinants.
The equality holds simultaneously for all times for any continuous version.

## Radial laws and Jacobi expansions

**Dirichlet reference laws.** [The simplex construction](../FlagAreas/Simplex/Reference.lean)
uses beta integrals and stick breaking to evaluate all nonnegative real
monomial moments. The Dirichlet probabilities with parameters $1+|u_j|$
satisfy the stationary Jacobi moment equations.

[Finite polynomial kernels](../FlagAreas/Simplex/Kernel.lean) recover
all simplex moments in the limit. The smoothed Jacobi densities satisfy
a scalar recurrence in the degree of the kernel.

**Positive transition densities.** [The density theorem](../FlagAreas/Simplex/Density.lean)
constructs a continuous strictly positive kernel on the closed simplex
relative to the Dirichlet law at positive times. Its product with the
Dirichlet weight gives the density relative to the common simplex measure.
The construction uses finite polynomial kernels and a uniform error bound.
[The spectral expansion](../FlagAreas/Spectral/Expansion.lean) groups the
Jacobi kernel by degree. Lean proves absolute convergence, joint continuity
in both endpoints, frequency and positive time, and uniform exponential
convergence to equilibrium. For $n\ge2$, the [closed-simplex identities](../FlagAreas/Spectral/Closed.lean)
include orthogonal projection by degree, mass one, strict positivity and
the Chapman–Kolmogorov equation at every pair of endpoints.
[Polynomial reproduction](../FlagAreas/Spectral/Polynomial.lean) identifies
the degree filtration of these projections.
[Shifted Jacobi polynomials](../FlagAreas/Jacobi/Normalize.lean) satisfy
the endpoint normalization and beta orthogonality formula in one variable.
The [Koornwinder family](../FlagAreas/Koornwinder/Constant.lean) is
orthonormal with the product normalization of §2.2.
[Koornwinder.jacobi_expansion](../FlagAreas/Koornwinder/Expansion.lean)
gives the absolutely convergent sum over all multi-indices for
$\kappa_j=1/2+|u_j|$, the parameters used in the paper’s transforms.

**Radial support and winding bounds.** [Support](../FlagAreas/Simplex/Support.lean)
proves that every positive-time Jacobi law has full support on the closed
simplex. Continuous interior versions of conditional formulas are therefore
unique. For Berger windings [`Winding.conditional`](../FlagAreas/Winding/Sphere.lean)
identifies a centered Gaussian conditional law given the radial path, and
[`Winding.estimate`](../FlagAreas/Winding/Sphere.lean) bounds the modulus of
the endpoint transform by $\exp(-t\min(1,b^2)\|u\|^2/2)$ throughout
the relative interior.

For arbitrary positive shapes, [SimplexJacobi.Operator](../FlagAreas/SimplexJacobi/Operator.lean) computes the barycentric differential operator on monomials. [Symmetry](../FlagAreas/SimplexJacobi/Symmetry.lean) proves its symmetry on polynomials using the Dirichlet moment recurrence. [Eigen](../FlagAreas/SimplexJacobi/Eigen.lean) proves the eigenvalue $-d(d+\sum_j a_j-1)$ for every normalized polynomial of total degree $d$, including at boundary points.

The finite [multinomial kernels](../FlagAreas/SimplexJacobi/Kernel.lean) are nonnegative and converge to the identity on polynomial tests. [Multiplier](../FlagAreas/SimplexJacobi/Multiplier.lean) diagonalizes each kernel by solving the recurrence for its projection on a single eigenfunction. The limit at infinity fixes the normalization.

For all positive shapes, [Block](../FlagAreas/SimplexJacobi/Block.lean) bounds the diagonal degree sums by the finite multinomial kernels. [Series](../FlagAreas/SimplexJacobi/Series.lean) gives a summable bound uniform on the closed simplex for times bounded away from zero. [Positive](../FlagAreas/SimplexJacobi/Positive.lean) proves strict positivity by rescaling the finite pure-death equations, and [Expansion](../FlagAreas/SimplexJacobi/Expansion.lean) sums unconditionally over all multi-indices.

The [Jacobi semigroup](../FlagAreas/SimplexJacobi/Semigroup.lean) preserves probability, acts diagonally on normalized eigenfunctions and composes pointwise at all positive times. Its density relative to the Dirichlet probability is [jointly continuous](../FlagAreas/SimplexJacobi/Continuity.lean) in all positive shapes, both simplex endpoints and positive time.

In the paper’s coordinates, [Reduced.weight_eq](../FlagAreas/Reduced/Weight.lean) gives the gamma-normalized density with the last coordinate replaced by one minus the sum of the others. [Reduced.density](../FlagAreas/Reduced/Density.lean) identifies the projected stick-breaking law with this density times Lebesgue measure on the open simplex, and `lift_law` restores the full barycentric law.

The [independent-coordinate generator](../FlagAreas/Reduced/Operator.lean) intertwines with the barycentric generator. [Restriction](../FlagAreas/Reduced/Restriction.lean) shows that the choice of polynomial extension does not affect the answer. [Reduced.Heat](../FlagAreas/Reduced/Heat.lean) gives symmetry, orthonormality, the heat series and the mass and composition identities for the independent coordinates.

The [completeness argument](../FlagAreas/SimplexJacobi/Complete.lean) works for any integrable real function orthogonal to every Jacobi polynomial. It first annihilates all monomial moments and then all event indicators. [Hilbert](../FlagAreas/SimplexJacobi/Hilbert.lean) builds a mathlib `HilbertBasis` and gives the norm-convergent expansion in real Dirichlet $L^2$.

The [closed operator graph](../FlagAreas/SimplexJacobi/Graph.lean) is densely defined and self-adjoint on real Dirichlet $L^2$. [Weak](../FlagAreas/SimplexJacobi/Weak.lean) identifies it by testing the differential expression against polynomials. [Resolvent](../FlagAreas/SimplexJacobi/Resolvent.lean) constructs a bounded inverse away from the listed eigenvalues and proves these exhaust the real spectrum in positive simplex dimension. [Core](../FlagAreas/SimplexJacobi/Core.lean) gives each eigenfunction as a finite degree sum and proves graph density of finite polynomial combinations.

The [symmetric contraction semigroup](../FlagAreas/SimplexJacobi/EvolutionL2.lean) is [strongly continuous](../FlagAreas/SimplexJacobi/StrongContinuity.lean). [KernelL2](../FlagAreas/SimplexJacobi/KernelL2.lean) proves its action on any real $L^2$ input agrees almost everywhere with the integral kernel. [Infinitesimal](../FlagAreas/SimplexJacobi/Infinitesimal.lean) proves that the right derivative at zero exists with value $g$ exactly when the pair belongs to the Jacobi graph.

The [specialization](../FlagAreas/JacobiProcess/Specialize.lean) identifies the earlier radial densities with the general expansion at shapes $1+|u_j|$ and time $2t$. [Moments](../FlagAreas/JacobiProcess/Moments.lean) proves the backward heat equation on polynomial tests starting at time zero. [Radial](../FlagAreas/JacobiProcess/Radial.lean) constructs and identifies the endpoint law even for boundary starts.

For a compact metric state space, [Skeleton](../FlagAreas/Skeleton/Limit.lean) constructs a path law preserving every continuous eigenfunction identity of the transition kernels. It appends one transition at a time on finite grids and takes a compact limit over all grids. [Past](../FlagAreas/Skeleton/Past.lean) extends the identities to arbitrary history events. Path continuity is a separate step.

For any positive shapes and any starting point in the closed simplex, [JacobiProcess.construct](../FlagAreas/JacobiProcess/Motion.lean) gives continuous paths, an adapted process and exact transitions on every past event. [Fourth](../FlagAreas/JacobiProcess/Fourth.lean) derives a uniform quadratic fourth-moment estimate from the generator inequalities, and [Continuity](../FlagAreas/JacobiProcess/Continuity.lean) applies it to the path law. At each fixed positive time the law is supported in the interior.

**Jacobi martingale problem.** [Problem.lean](../FlagAreas/JacobiProcess/Problem.lean)
proves that, for continuous adapted paths with a prescribed initial point, the
polynomial martingale problem is equivalent to the conditional transition law.
The [forward equation](../FlagAreas/JacobiProcess/Forward.lean) follows by finite
spectral expansion on each past event. In the reverse direction each eigenmode
satisfies a scalar differential equation. This yields
[path law uniqueness](../FlagAreas/JacobiProcess/Law.lean) and the
[strong Markov rule](../FlagAreas/JacobiProcess/Strong.lean) for arbitrary finite
stopping times, including unbounded ones.

**Boundary behavior.** [Entrance.lean](../FlagAreas/JacobiProcess/Entrance.lean)
distinguishes fixed-time interiority for every positive shape vector from
simultaneous positivity for all positive times in each coordinate of shape
at least one. This includes starts on the face itself. The proof uses
[polynomial truncations](../FlagAreas/JacobiProcess/Barrier.lean) of $-\log x_i$
and a [maximal inequality](../FlagAreas/JacobiProcess/NoHit.lean).

**Global flag projection.** [Projection.lean](../FlagAreas/JacobiProcess/Projection.lean)
intertwines the normal flag generator with twice the Jacobi polynomial generator
at unit shapes, even on the boundary. [Speed.lean](../FlagAreas/JacobiProcess/Speed.lean)
gives the law of the weights through every finite horizon given prescribed
initial weights. The transition rule at arbitrary finite stopping times uses
the original filtration and allows arbitrary initial distributions.

**Comparison with the sphere.** [Sphere.lean](../FlagAreas/JacobiProcess/Sphere.lean)
gives the same projection and stopped transition formula for every Berger
speed. [Compare.lean](../FlagAreas/JacobiProcess/Compare.lean) proves that the
entire processes of flag weights and squared sphere coordinates agree in law
whenever the initial radial distributions agree, including random and
singular starts.

**Pathwise uniqueness of the radial equation.** [Equation.lean](../FlagAreas/StrongRadial/Equation.lean)
extracts a standalone simplex equation from the polar equations.
[Unique.lean](../FlagAreas/StrongRadial/Unique.lean) proves indistinguishability
of continuous interior solutions on a common filtered probability space with
the same initial masses and the same upper-triangle Brownian motions.
No agreement is required for the lower triangle or diagonal.

**Recovery from the radial drivers.** [Input.lean](../FlagAreas/StrongRadial/Input.lean)
proves `StrongRadial.solution_map`. A measurable function of the initial
masses and the upper triangle of the drivers stopped at time $t$ recovers
the mass vector at $t$. The equality holds simultaneously for all $t\ge0$
almost surely.

**Independence of the angular drivers.** [Split.lean](../FlagAreas/StrongRadial/Split.lean)
combines the radial and angular coordinates of two independent copies
of the driving Brownian motion. [Independence.lean](../FlagAreas/StrongRadial/Independence.lean)
proves that the whole mass path is independent of the lower triangle
and diagonal of the original drivers. `flag_independent` applies this
to every reconstructed flag system, allowing random initial masses.
The angles themselves still depend on the masses through their coefficients.

**Strong existence.** [Transfer.lean](../FlagAreas/StrongRadial/Transfer.lean)
transports a radial solution to any filtered probability space with a
Brownian family of the same rates and the same initial mass distribution.
[Main.lean](../FlagAreas/StrongRadial/Main.lean) gives existence and pathwise
uniqueness for the horizontal rates and any prescribed time-zero measurable
initial vector almost surely in the open simplex.

**Standalone Jacobi identification.** [Restart.lean](../FlagAreas/StrongRadial/Restart.lean)
proves uniqueness in law from the initial distribution and restarts the
equation on past events. [Jacobi.lean](../FlagAreas/StrongRadial/Jacobi.lean)
shows preservation of the open simplex and gives the Jacobi transition
kernel at twice the elapsed time after any finite stopping time, on the
original filtration. The shape vector consists of ones.

**Conditioning on the whole radial path.** [Infinite.lean](../FlagAreas/Gaussian/Infinite.lean)
extends the conditional increment identity to the sigma algebra of all
nonnegative radial observations. [Whole.lean](../FlagAreas/Gaussian/Whole.lean)
applies this to flag areas and Berger windings. For each fixed finite grid
the increments remain conditionally independent centered Gaussian vectors,
with the same covariance differences, even given all future masses.

**Strong angular reconstruction.** [StrongAngle/Main.lean](../FlagAreas/StrongAngle/Main.lean)
constructs the radial and angular processes on a prescribed Brownian space
from any time-zero measurable interior mass vector. The angular sums
converge in probability along every deterministic mesh sequence. The pair
is pathwise unique and its path law depends only on the initial mass law.

**Joint flag comparison.** [Flag.lean](../FlagAreas/StrongAngle/Flag.lean)
identifies the joint law of a standalone solution with that of the masses
and areas of any reconstructed flag system with the same initial masses in
law. It gives the product Cauchy limit. [Condition.lean](../FlagAreas/StrongAngle/Condition.lean)
transfers the conditional Gaussian increment laws for both finite and
infinite radial observation horizons.

**Endpoint transforms for strong solutions.** [Endpoint.lean](../FlagAreas/StrongAngle/Endpoint.lean)
proves the two-point Fourier ratio for random starts. Given the full
filtration at time $s$ and the final masses at time $s+t$, the transform
of the angular increment is the same ratio evaluated at those masses.

## Endpoint transforms and changes of measure

**Finite-time transforms.** [The endpoint equations](../FlagAreas/Endpoint/Comparison.lean)
apply to every radial monomial multiplied by the weighted Fourier mode.
They determine these expectations uniquely for the matrix and angular
problems. Changing the constant angular coefficients from $B$ to $C$
multiplies each expectation by $\exp(t u^T(B-C)u)$ at fixed initial data.

[The normalized endpoint transform](../FlagAreas/Endpoint/Probability.lean)
defines a probability absolutely continuous with respect to the radial
endpoint law. Its positivity follows from the moment equations and positive
Bernstein approximation on the simplex.

**Conditional Fourier formula (§4.3).** [`matrix_conditional`](../FlagAreas/Endpoint/Law.lean)
constructs the unique family of shifted simplex laws $Q_t^u$ for nonnegative
times via the Jacobi moment equations. With $R_t$ the radial law, $x$ the
starting weights, $Y_t$ the current weights and $A_t$ the row windings,

$$
\mathbb E[e^{i\langle u,A_t\rangle}\mid Y_t]
=e^{-(\mathrm{rate}(u)+u^T B u)t}
\prod_j(x_j/Y_{t,j})^{|u_j|/2}
\frac{dQ_t^u}{dR_t}(Y_t).
$$

This holds almost surely for each fixed time and frequency. The horizontal
case has $B=0$ and the full unitary case has $B=I$.
[The continuous version](../FlagAreas/Simplex/Formula.lean) uses the ratio

$$
\frac{q^u_{2t}(x,y)}{q^0_{2t}(x,y)}
\frac{W^u(y)}{W^0(y)}
$$

at each interior endpoint $y$. Here $u$ labels the Dirichlet parameters
$1+|u_j|$. The construction uses the Jacobi moment problem and polynomial
approximation. The orthogonal-polynomial expansion and the conditional
Gaussian law are proved separately.

**Change of measure (§4.3).** [The likelihood](../FlagAreas/Change/Density.lean)
is strictly positive almost surely. [Its martingale property](../FlagAreas/Change/Martingale.lean)
gives equivalent, consistent probabilities on every finite horizon.
[The tilted endpoint law](../FlagAreas/Change/Jacobi.lean) at any earlier
time is exactly $Q_t^u$. For $n\ge 2$, [the Markov property](../FlagAreas/Change/Events.lean)
holds for the original filtration under the tilted law. Given the past at
$s<t\le T$, the density at $y$ is $p^u_{t-s}(Y_s,y)$ relative to the
Dirichlet law with parameters $1+|u_j|$.
[The change-of-measure identity](../FlagAreas/Change/Transform.lean)
applies to path functionals, with the horizontal density expressed in
terms of the diagonal potential from the paper.

**Logarithmic radii (§4.3).** [Girsanov/Log.lean](../FlagAreas/Girsanov/Log.lean)
proves the stochastic integral equation for $\log |U_{rj}|$ with drift
$-(n-1)$ in the horizontal model. [Tilt](../FlagAreas/Girsanov/Tilt.lean)
identifies the likelihood as the exponential of the weighted sum of
these compensated increments minus half the integrated squared shift.
[Girsanov.brownian](../FlagAreas/Girsanov/Brownian.lean) proves that
subtracting the time integral of this shift from the upper triangular
drivers gives Brownian motion under the tilted law through any fixed
horizon. The lower triangular drivers are unchanged. The joint
increment law holds on every event in the original past filtration.

[tilted_flag_sde](../FlagAreas/Girsanov/Flag.lean) realizes these changes
of measure on one flag diffusion for all frequencies $u$ and horizons.
Writing $x_k=|U_{rk}|^2$, the new radial drift is
$2(1+|u_k|-(n+\sum_j |u_j|)x_k)$. The angular equation retains its
original coefficients. The Brownian assertion under each tilted law
ends at that law's horizon.

**Two random endpoints.** [TwoPoint/Flag.lean](../FlagAreas/TwoPoint/Flag.lean)
gives the conditional characteristic function of the area given both
the initial and final weights. The ratio in §4.3 is jointly measurable
and bounded by one throughout the interior.

**Area increments.** [TwoPoint/Increment.lean](../FlagAreas/TwoPoint/Increment.lean)
conditions the increment over any fixed interval on its two radial
endpoints or on the intervening weight path.

**Conditioning on the past.** [TwoPoint/Past.lean](../FlagAreas/TwoPoint/Past.lean)
shows that once the final weights are given, the entire past enters the
increment transform only through the starting weights.
[TwoPoint/Stable.lean](../FlagAreas/TwoPoint/Stable.lean) proves the same
Cauchy limit for future increments under conditioning on any event of
positive probability in the starting filtration.

**Path law under the tilt.** [Tilt.lean](../FlagAreas/JacobiProcess/Tilt.lean)
identifies the entire radial history through any finite horizon under the
change of measure with the Jacobi process of shapes $1+|v_j|$ observed at
time $2t$. [Functional.lean](../FlagAreas/JacobiProcess/Functional.lean) gives
the corresponding Feynman–Kac identity. In `chart_fourier`, one may restrict
the area or winding Fourier transform to any measurable event of that
radial history. The right side is a weighted expectation under the
independently constructed Jacobi law.

## Berger and round sphere windings

**Winding extension.** [`angular_limit`](../FlagAreas/Winding.lean) allows
arbitrary deterministic starting angles and a fixed matrix of corrections
to the angular second derivatives. [`winding_limit`](../FlagAreas/Winding.lean)
specializes this theorem to the Berger coefficients, including the round
case. It assumes that the angular and radial processes solve the indicated
martingale problem. [`Berger.sphere_winding`](../FlagAreas/Berger/Existence.lean)
constructs a process for each speed $b$ and every unit complex vector
with nonzero coordinates. A transposed frame with diagonal speed $b$
gives a sphere-valued path. The row stays away from every coordinate
hyperplane and has continuous lifted arguments. Lean proves the continuous
conditional formula with scalar correction
$\sum_j u_j^2 + (b^2-2)(\sum_j u_j)^2/2$ and the joint Cauchy limit.

[`Berger.sphere_diffusion`](../FlagAreas/Berger/Sphere.lean) gives these results
for a solution of the sphere martingale problem on arbitrary ambient
$C^2$ tests. Its generator is half the round Laplacian plus
$(b^2-1)T^2/2$, where $T$ generates common phase rotation.

[`Berger.Diffusion.law`](../FlagAreas/Berger/Law.lean) proves uniqueness
of the path law for any fixed speed and initial distribution, including
the horizontal case $b=0$. The proof uses mixed moments of complex linear
forms on the sphere.

[`Berger.rotation_law`](../FlagAreas/Berger/RotationLaw.lean) identifies
the path law after multiplying every coordinate by $e^{icB_t}$ for
independent real Brownian motion $B$. The new speed satisfies
$d^2=b^2+c^2$, so one can start with the horizontal diffusion.

[`Berger.round_representation`](../FlagAreas/Berger/LiftLaw.lean)
constructs the independent Brownian input and proves the second
process identity of Section 5. Adding it to every lifted round winding
gives the joint radial and winding law at speed $\sqrt{2}$.

[`SkewProduct.unitary_law`](../FlagAreas/SkewProduct/Stage.lean)
proves the unitary skew product on the path σ-algebra. Starting at the
same frame, the full process has the law of the horizontal one with
independent Brownian rotations of its columns at speed $\sqrt{2}$.

[`SkewProduct.representation`](../FlagAreas/SkewProduct/Representation.lean)
combines both Section 5 identities. Start from any nested flag and sphere
point with matching positive squared moduli. The theorem constructs a
flag diffusion with its area, a speed $\sqrt{2}$ sphere diffusion, and
a round diffusion. It proves equality of the following joint path laws

$$
(\lambda,\theta+\sqrt{2}\,\beta)
\ \overset{d}{=}\ (\lambda^{\sqrt{2}},\Delta\eta_{\sqrt{2}})
\ \overset{d}{=}\ (\lambda^1,\Delta\eta_1+B\mathbf 1).
$$

Here $\Delta\eta$ denotes the continuous argument increment from time zero.
The coordinates of $\beta$ are independent. The independent inputs on the
two sides are realized by product probability measures.

**Winding density.** [`Winding.sphere_density`](../FlagAreas/Winding/Main.lean)
starts at any sphere point with nonzero coordinates and any nonzero speed.
For each positive time the inverse Fourier integral is nonnegative and
jointly continuous in the interior radial endpoint and the winding vector.
Almost surely in the endpoint it gives the Lebesgue density of the regular
conditional law. [Inversion](../FlagAreas/Inversion/Test.lean) proves the
underlying Fourier inversion theorem for probability measures by Gaussian
smoothing. For **every** prescribed interior radial endpoint,
[Bridge.bridge_limit](../FlagAreas/Bridge/Law.lean) proves weak convergence
of the winding laws conditioned on shrinking radial balls. The limiting
law has the explicit characteristic function at all speeds. At nonzero
speed its density has mass one and is [jointly continuous](../FlagAreas/Bridge/Density.lean)
in speed, time, both endpoints and winding.
[The lifted transition kernel](../FlagAreas/Bridge/Turns.lean) composes
at fixed endpoints, with the angular variable measured in turns.
[Periodization](../FlagAreas/Period/Series.lean) gives a continuous Fourier
representative for the density with angles taken modulo one turn.
[The midpoint argument](../FlagAreas/Period/Pointwise.lean) gives pointwise
equality of this representative with the sum over lifts, including at the
return point. The resulting loop weights are nonnegative and sum to one.
[Loop.sphere](../FlagAreas/Loop/Main.lean) identifies each weight as the
limit of the probability of that winding class given a near return of
the Berger diffusion. The conditioning sets form a
[neighborhood basis](../FlagAreas/Loop/Polar.lean) at the initial sphere point.

## Spherical volume and heat kernel

**Spherical volume.** [Surface.sphere](../FlagAreas/Surface/Main.lean)
expresses the winding probabilities as the ratio in §5, using the
diagonal value of a transition density against normalized spherical
volume. [The polar decomposition](../FlagAreas/Surface/Polar.lean)
identifies that volume with the product of uniform simplex probability
and Haar probability on the torus of phases.

[Metric.green](../FlagAreas/Metric/Symbol.lean) proves integration by parts
for twice the Berger generator against normalized spherical volume,
including the horizontal case. The proof computes the covariance of
column velocities and uses the Haar law of a unitary column.

For nonzero speeds [Metric.inverse_metric](../FlagAreas/Metric/Tensor.lean)
identifies that covariance with the inverse of the positive Berger metric.
[Metric.weak and Metric.unique](../FlagAreas/Metric/Weak.lean) show that
twice the real generator satisfies the weak Laplace–Beltrami identity
and that this identity determines its values throughout the sphere.

[Metric.iff](../FlagAreas/Metric/Converse.lean) equates the real weak
Laplacian martingale problem and the complex ambient Berger problem.
For nonzero speed, [Metric.Problem.law](../FlagAreas/Metric/Converse.lean)
gives path-law uniqueness from the initial distribution.

[Spherical.start](../FlagAreas/Spherical/Start.lean) constructs the Berger
process from any initial sphere distribution, including starts with zero
coordinates, at all speeds. For nonzero speed this also gives existence
for the real weak problem.

[Spherical.entrance](../FlagAreas/Spherical/Entrance.lean) proves that every
Berger diffusion, at any speed and with any initial distribution, has
all coordinates nonzero simultaneously at all strictly positive times
almost surely.

For nonzero speed and complex dimension at least two,
[Spherical.irreducible](../FlagAreas/Spherical/Support.lean) gives positive
probability of every open sphere neighborhood at a later time on any
positive-probability past event, even from a singular start.

[Spherical.Driver.future](../FlagAreas/Spherical/Future.lean) gives the
whole future path law on any past event by running an independent frame
motion from the current position. This holds for every speed and includes
observation time zero.

[Spherical.Driver.feller](../FlagAreas/Spherical/Feller.lean) gives continuous
dependence of expectations on the starting point. The
[strong transition law](../FlagAreas/Spherical/Strong.lean) covers arbitrary
finite stopping times for all speeds.

The Berger transition law is a measurable Markov kernel on the regular sphere.
`Doob.propagate` handles events in the original filtration, and
`Doob.path_markov` handles the entire observed position history of the lifted path.
`Doob.semigroup` includes zero time.

`Doob.convolution` proves the Chapman–Kolmogorov identity pointwise at all
regular endpoints for unequal positive times. `Doob.backward` propagates a
fixed terminal heat density on every event in the observed past.

For nonzero Berger speed and complex dimension at least two,
[GlobalHeat](../FlagAreas/GlobalHeat/Law.lean) extends the polar formula across
all coordinate zeros. The heat kernel relative to normalized sphere volume is
strictly positive, jointly continuous in its two endpoints at each positive
time, symmetric and invariant under simultaneous unitary rotations. It gives
the transition law after any finite stopping time and satisfies pointwise
convolution on the entire sphere.

The [mixing estimate](../FlagAreas/GlobalHeat/Events.lean) is uniform over
sphere points and target events. For some $C>0$ and $0<q<1$ the relative
density error is at most $Cq^k$ at every time $t\ge k+1$. The estimate
also applies after any finite stopping time.

## Winding numbers and pinned loops

The [general winding-number lemma](../FlagAreas/Yor/Atoms.lean) in §5
also holds for arbitrary measurable radial and conditional angular densities.
`Yor.formula` identifies the regular conditional probability of each angle
lift, simultaneously for all integer shifts and angle representatives at
almost every sphere point of positive density.

**Continuous loops.** [Pinned.sphere](../FlagAreas/Pinned/Main.lean)
constructs the midpoint bridge for $n\ge2$, $b\ne0$, a unit starting
point with all coordinates nonzero and any duration $T>0$.
Two conditionally independent paths from the starting point meet at a
random midpoint. Reversing the second gives a continuous sphere loop.
Almost surely each coordinate stays nonzero and the winding, computed
from the joined path, belongs to $2\pi\mathbb Z^n$. For every $k$,
the probability of $2\pi k$ equals the corresponding loop weight.

[Doob.sphere](../FlagAreas/Doob/Main.lean) identifies this same loop law
as a Berger bridge. For every $0\le s<T$, the law of the position
history through $s$ is absolutely continuous with respect to the ordinary
Berger history from $z$, with density
$$
\frac{p_{T-s}(Z_s,z)}{p_T(z,z)}.
$$
This includes observations on both sides of the joining time.
[Doob.winding](../FlagAreas/Doob/Unique.lean) transfers the winding
probabilities to any realization with these histories and the prescribed
return point.

[Positive.sector](../FlagAreas/Positive/Main.lean) proves that every integer
winding vector has strictly positive loop probability. The lifted winding
density is strictly positive at every displacement for all regular radial
endpoints, positive times and nonzero Berger speeds.

[Doob.equivalent](../FlagAreas/Doob/Equivalent.lean) gives mutual absolute
continuity of the histories before return. [Doob.conditional](../FlagAreas/Doob/Conditional.lean)
identifies the conditional law at a later time given the entire observed
past by weighting the ordinary transition with the return-density ratio.

For any observation time through the midpoint, `Doob.early` proves that
the pinned loop history has the ordinary Berger path law weighted by the
remaining return density divided by the full diagonal density.

`Doob.pair_events` gives the joint law of events on both sampled halves.
`Doob.Dual.move` and `Doob.Dual.observe` propagate a common density for
forward and reversed observations.

For every $s<T$, [Return.history_limit](../FlagAreas/Return/History.lean)
proves convergence of conditional probabilities for every measurable
event of the position history through $s$. The endpoint at $T$ is
conditioned to lie in shrinking sets of positive spherical volume around
the starting point. The limit is the pinned loop law.

The [terminal oscillation estimate](../FlagAreas/Return/Tail.lean)
bounds the chance of a displacement larger than a fixed threshold during
the last short interval, uniformly over the conditioning set at the endpoint.
Its proof uses time reversal of a weighted segment.

[Return.sphere](../FlagAreas/Return/Weak.lean) proves that the conditional
position laws converge weakly on $C([0,T],ℂ^n)$ with the uniform metric
to the constructed pinned loop. This includes the return time. The same
limit works for any sequence of measurable endpoint sets shrinking to
the regular start with eventually positive spherical volume, and more
generally for countably generated filters. Here $n≥2$, $b≠0$ and $T>0$.

[Return.variation](../FlagAreas/Return/Sectors.lean) gives convergence in
total variation of the winding class on the whole integer lattice. The
class is obtained by subtracting the principal endpoint displacement
in turns from the lifted displacement. No countability condition on the
filter is needed for this result.

## Euclidean Brownian motion and Spitzer limits

**Exponential clock.** [The clock](../FlagAreas/Clock/Adapted.lean)
is the inverse of the integral of the squared geometric Brownian radius.
It is a stopping time in the radial filtration. For drift $a>0$ the
[logarithmic asymptotic](../FlagAreas/Clock/Random.lean) is
$A_t/\log t\to 1/(2a)$ almost surely, with $a=n-1$ in the Euclidean application.
[Euclidean.skew_exists](../FlagAreas/Euclidean/Skew.lean) constructs the
radial and round-sphere skew product at any start with nonzero coordinates.
Its pathwise winding divided by $A_t$ converges jointly to independent
Cauchy variables of scale $n-1$. Multiplication by $2/\log t$ instead
gives independent standard Cauchys. [Lamperti.fair](../FlagAreas/Lamperti/Fair.lean)
proves the polynomial martingale identities in spherical time.
[Lamperti.fourier_fair](../FlagAreas/Lamperti/Fourier.lean) extends
these identities to plane waves by stopping at a radius threshold.
[Lamperti.skew_brownian](../FlagAreas/Lamperti/Brownian.lean) proves that the
skew product is Euclidean Brownian motion. Each increment is independent
of the entire past. Its real and imaginary coordinates are independent
centered Gaussians of variance equal to the elapsed time.
[Brownian.windings](../FlagAreas/Lamperti/Windings.lean) transfers the clock
asymptotic, nonvanishing and both winding limits to every such Brownian
motion. [Brownian.spitzer](../FlagAreas/Lamperti/Spitzer.lean) also gives the
one-coordinate limit, including planar Brownian motion. Only the chosen
coordinate has to start away from zero in that theorem.

For Euclidean Brownian motion, [Planar.winding](../FlagAreas/Planar/Main.lean)
identifies the lifted argument with the Itô integral in §5. It permits any
deterministic partitions with vanishing mesh, including repeated times.
Only the chosen complex coordinate must start away from zero.

The [vector sums](../FlagAreas/Planar/Joint.lean) converge jointly in
probability. Every version of the integral has both joint Cauchy limits
in §5 when all starting coordinates are nonzero and $n\ge2$.

## Separate speeds in §5

[Speeds.speedDir](../FlagAreas/Speeds/Directions.lean) gives column $j$ of the
unitary noise its own diagonal speed $c_j$. The speeds $0$ and $\sqrt2$
recover horizontal and unitary Brownian motion.
[Speeds.spun_problem](../FlagAreas/Speeds/Prescribed.lean) multiplies a
horizontal motion by independent Brownian rotations $e^{ic_j\beta_j}$ of its
columns on the same probability space. The product solves the matrix
martingale problem with these speeds.

[Speeds.row_transition](../FlagAreas/Speeds/Markov.lean) proves the strong
Markov property of each row, for any skew-Hermitian noise directions.
[Manuscript.WithArea.unequal_speeds](../FlagAreas/Manuscript/Speeds.lean)
combines these facts for the process with coordinates
$\sqrt{\lambda_j}\,e^{i(\theta_j+c_j\beta_j)}$.

## Finite-dimensional Cauchy limit

[Scaling.flag](../FlagAreas/Scaling/Flag.lean) strengthens the joint limit in §4.4.
For $n\ge 2$, a global flag diffusion starting almost surely in the chart,
and any almost surely continuous stochastic area version, take a fixed grid
$0\le a_0\le \dots\le a_d$. As $t$ tends to infinity the vectors

$$
\left(\frac{A(ta_{i+1})-A(ta_i)}{t}\right)_{0\le i<d}
$$

converge jointly in distribution to independent increments. In block $i$
the coordinates are independent centered Cauchy variables of scale
$(n-1)(a_{i+1}-a_i)$. A repeated time gives the zero vector.
[Scaling.target](../FlagAreas/Scaling/Grid.lean) defines the product law.
This establishes finite-dimensional convergence. It makes no claim of
tightness in a path topology.

[Scaling.sphere](../FlagAreas/Scaling/Flag.lean) gives the same limit for
the Berger matrix model at any speed with a deterministic initial frame
in the chart. [Scaling.strong](../FlagAreas/Scaling/Strong.lean) treats the
standalone horizontal equations with prescribed drivers and random interior
initial weights.

## Lemmas for the joint area limit

| File | Result |
| --- | --- |
| [Jacobi](../FlagAreas/Jacobi.lean) | The singular terms cancel after substituting derivatives of the power product. |
| [Weight](../FlagAreas/Weight.lean) | Dropping a terminal weight from a unit phase costs at most the expected weight deficit. |
| [Transform](../FlagAreas/Transform.lean) | The explicit weighted expression converges. The area transform has the same limit given a vanishing error bound. The winding correction preserves this limit. |
| [WeakLimit](../FlagAreas/WeakLimit.lean) | A continuous-time Lévy reduction and a product characteristic function calculation. |
| [Cauchy](../FlagAreas/Cauchy.lean) | The centered Cauchy characteristic function at all nonnegative scales, by Fourier inversion. |
| [LimitLaw](../FlagAreas/LimitLaw.lean) | Identifies the independent product law and specializes weak convergence to it for $n\ge 2$. |
| [Boundary](../FlagAreas/Boundary.lean) | Derives the error estimate and weak convergence from the weighted identity and boundary control. |
| [Moments](../FlagAreas/Moments.lean) | Derives boundary control from the radial generator equations and applies it to weak convergence. |
| [Eigenfunction](../FlagAreas/Eigenfunction.lean) | Computes the joint generator on the Fourier modes. |
| [WeightedIdentity](../FlagAreas/WeightedIdentity.lean) | Derives the integrated formula and area limit. |
| [Localization](../FlagAreas/Localization.lean) | Removes stopping times and proves the differential Dynkin identity. |
| [Localizing](../FlagAreas/Localizing.lean) | Replaces the random times in a local test by stopping times of the right-continuous filtration. |
| [MartingaleLimit](../FlagAreas/MartingaleLimit.lean) | Verifies the bounds and deduces the area limit. |
| [JointProblem](../FlagAreas/JointProblem.lean) | Obtains both test families from one martingale problem. |
| [Maximal](../FlagAreas/Maximal.lean) | Proves a maximal inequality for localized martingale tests on a finite horizon. |
| [NonExit](../FlagAreas/NonExit.lean) | Rules out boundary hits and gives the limit from closed-box paths. |
| [Angular](../FlagAreas/Angular.lean) | Computes the perturbed eigenvalue and the Berger correction. |
| [Winding](../FlagAreas/Winding.lean) | Transfers the Cauchy limit to the angular generator family. |
