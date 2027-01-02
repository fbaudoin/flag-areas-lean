module

import FlagAreas.Manuscript

/-! Supporting results for the definition of area, the common model and the final displays. -/

open FlagAreas

-- §4.2, lines 777–792. Signed area, all partitions and uniqueness
#check Manuscript.areaStep_complex
#check Manuscript.area_iff
#check Manuscript.area_exists
#check Manuscript.WithArea.partitions
#check Manuscript.WithArea.unique

-- §4.3, lines 907–921. Fixed-frequency conditioning and the common realization
#check Manuscript.conditional_transform
#check Manuscript.transform_sign
#check Manuscript.realization

-- §5, lines 1120–1129. Common rotation and cancellation for the round metric
#check Manuscript.winding_transform
#check Manuscript.round_sign

-- §5, lines 1202–1211. Densities with respect to uniform mass law and radians
#check Manuscript.normalized_volume
#check Manuscript.sphere_history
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
