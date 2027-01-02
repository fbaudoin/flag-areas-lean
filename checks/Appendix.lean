module

import FlagAreas.Manuscript

/-! Additional displays in the prose after the final numbered result. -/

open FlagAreas

-- §5, lines 1202–1211. Densities with respect to uniform mass law and radians
#check Manuscript.normalized_volume
#check Manuscript.sphere_densities
#print Manuscript.radialDensity
#print Bridge.pdf
#print Bridge.phi
#check Manuscript.winding_characteristic
#check Bridge.density_cont
#check Manuscript.windingLaw_cont

-- §5, lines 1213–1235. Conditioning a return bridge at a fixed point
#check Manuscript.bridge_exists
#check Manuscript.bridge_winding
#print Manuscript.angle
#print Manuscript.bridgeProbability
#check Manuscript.bridge_probability
