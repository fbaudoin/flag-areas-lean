module

import FlagAreas.Manuscript

/-!
# EJP2504-019, revised manuscript

Run `lake env lean Manuscript.lean` for the thirteen statements and their
principal definitions. See docs/REMAINING.md for conventions and review notes.
The theorem FlagAreas.Manuscript.realization constructs a common model.
-/

open FlagAreas

-- §3.2, line 479. Affine stochastic equation
#check Manuscript.affine_sde
#print Driver.entrySum

-- §3.2, line 505. Quadratic covariations
#check Manuscript.covariations
#print Manuscript.bracket

-- §3.2, line 543. Flag Laplacian
#check Manuscript.flag_laplacian
#print Affine.laplacian
#print Manuscript.GeneratorTest
#print Patching.increment
#print LocalTest

-- §3.3, line 589. Radial diffusion and Jacobi time change
#check Manuscript.radial
#print Polar.radialSum
#print Polar.massGenerator

-- §4.1, line 684. Connection form
#check Bundle.connection

-- §4.2, line 794. Horizontal lift
#check Manuscript.WithArea.horizontal_lift
#print Manuscript.areaStep
#print Manuscript.areaSum
#print Manuscript.WithArea

-- §4.2, line 829. Joint generator
#check Manuscript.WithArea.cylindrical
#print Joint.smallGenerator
#print Manuscript.StrongTransition

-- §4.2, line 872. Radial process and Gaussian conditional law
#check Manuscript.WithArea.polar
#print jointGenerator
#print Manuscript.sigma
#print Manuscript.polarTransition

-- §4.3, line 907. Conditional transform
#check Manuscript.WithArea.endpoint_distribution
#print Manuscript.transform

-- §4.4, line 1029. Joint area limit
#check Manuscript.area_limit
#print Manuscript.IndependentCauchy

-- §5, line 1082. Joint process laws
#check Manuscript.WithArea.process_laws
#print Berger.Arguments

-- §5, line 1131. Winding limit
#check Manuscript.winding_limit

-- §5, line 1181. Conditional probabilities on the angular lattice
#check Yor.lattice
#print Yor.uniform
