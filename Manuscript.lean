module

import FlagAreas

/-!
# EJP2504-019, revised manuscript

Run `lake env lean Manuscript.lean` to print the formal statements in paper
order. Several results use more than one declaration. See docs/REMAINING.md
for the conventions and the scope of the comparison.
-/

open FlagAreas

-- §3.2, line 479. Affine stochastic equation
#check Driver.affine_entries
#check Driver.Brownian.full
#check Driver.matrixEntry_upper
#check Driver.matrixEntry_diag
#check Algebra.entry_brackets
#check Driver.Brownian.estimate
#check Driver.Solution.affine

-- §3.2, line 505. Quadratic covariations
#check Variation.affine_entries
#check Variation.flag

-- §3.2, line 543. Flag Laplacian
#check Normal.Diffusion.affine_laplacian
#check Affine.extension_independent
#check Affine.intrinsic
#check Affine.small_test
#print Affine.laplacian
#check Normal.Diffusion.affine_test
#check Geometry.unitary_affine_generator
#check Atlas.problem_iff

-- §3.3, line 589. Radial diffusion and Jacobi time change
#check Polar.prescribed_radial
#check Driver.Brownian.upper
#check Normal.Diffusion.mass_test
#print Polar.massGenerator
#check Polar.radial_equation
#check JacobiProcess.flag_radial

-- §4.1, line 684. Connection form
#check Bundle.connection
#check Bundle.invariant
#check Bundle.angular
#check Bundle.kernel

-- §4.2, line 794. Horizontal lift
#check Joint.prescribed_lift
#check Joint.small_lift
#check Joint.flag_area
#check Transport.exists_lift
#check SkewProduct.lift_area

-- §4.2, line 829. Joint generator
#check Joint.cylindrical
#check Joint.small_test
#print Joint.smallGenerator
#check Joint.prescribed_generator
#check Joint.generator_eq
#check Polar.coupled
#check Variation.flag_cross

-- §4.2, line 872. Radial process and Gaussian conditional law
#check Gaussian.masses_and_areas
#check Gaussian.horizontal_covariance
#print jointGenerator
#check Geometry.horizontal_squares
#check Variation.flag_polar
#check Gaussian.flag_whole

-- §4.3, line 907. Conditional transform
#check conditional_flag_area
#check TwoPoint.flag_formula
#check TwoPoint.prescribed
#check TwoPoint.conditional_transform
#check TwoPoint.mass_transform
#print TwoPoint.display
#check JacobiProcess.matrix_time

-- §4.4, line 1029. Joint area limit
#check polar_flag_sde
#check TwoPoint.area_limit
#check Area.IsArea.all_sums
#check Area.IsArea.cauchy
#check cauchy_marginal
#check cauchy_independent
#check charFun_limitLaw

-- §5, line 1082. Joint process laws
#check SkewProduct.sphere_nonexit
#check SkewProduct.universal
#check SkewProduct.process_laws
#check SkewProduct.argument_laws

-- §5, line 1131. Winding limit
#check Berger.sphere_diffusion
#check Berger.Diffusion.winding_limit
#check Berger.Diffusion.arguments
#check Berger.Arguments.cauchy
#check Scaling.sphere

-- §5, line 1181. Conditional probabilities on the angular lattice
#check Yor.formula
#check Yor.conditional_atoms
#check Yor.uniform_masses
#check Yor.density
#check Yor.lattice
