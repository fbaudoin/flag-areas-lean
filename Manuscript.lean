module

import FlagAreas.Manuscript

/-!
# Brownian motion and stochastic areas on complex full flag manifolds

Run `lake env lean Manuscript.lean` for the thirteen statements and their
principal definitions. See docs/REMAINING.md for conventions and review notes.
The theorem FlagAreas.Manuscript.realization constructs a common model.
-/

open FlagAreas

-- §3.2, line 354. Affine stochastic equation
#check Manuscript.affine_sde
#print Driver.entrySum

-- §3.2, line 380. Quadratic covariations
#check Manuscript.covariations
#print Manuscript.bracket

-- §3.2, line 418. Flag Laplacian
#check Manuscript.flag_laplacian
#print Affine.laplacian
#print Manuscript.GeneratorTest
#print Patching.increment
#print LocalTest

-- §3.3, line 464. Radial diffusion and Jacobi time change
#check Manuscript.radial
#print Polar.radialSum
#print Polar.massGenerator

-- §4.1, line 559. Connection form
#check Bundle.connection

-- §4.2, line 669. Horizontal lift
#check Manuscript.WithArea.horizontal_lift
#print Manuscript.areaStep
#print Manuscript.areaSum
#print Manuscript.WithArea

-- §4.2, line 704. Joint generator
#check Manuscript.WithArea.cylindrical
#print Joint.smallGenerator
#print Manuscript.StrongTransition

-- §4.2, line 747. Radial process and Gaussian conditional law
#check Manuscript.WithArea.polar
#print jointGenerator
#print Manuscript.sigma
#print Manuscript.polarTransition

-- §4.3, line 782. Conditional transform
#check Manuscript.WithArea.endpoint_distribution
#print Manuscript.transform

-- §4.4, line 904. Joint area limit
#check Manuscript.area_limit
#print Manuscript.IndependentCauchy

-- §5, line 957. Joint process laws
#check Manuscript.WithArea.process_laws
#print Berger.Arguments

-- §5, line 1006. Winding limit
#check Manuscript.winding_limit

-- §5, line 1056. Conditional probabilities on the angular lattice
#check Yor.lattice
#print Yor.uniform
