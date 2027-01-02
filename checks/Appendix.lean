import FlagAreas.Manuscript
import Lean

/-! Supporting results for the definition of area, the common model and the final displays. -/

open FlagAreas

-- §4.2, lines 777–792. Signed area, all partitions and uniqueness
#check Manuscript.areaStep_complex
#check Manuscript.area_iff
#check Manuscript.area_exists
#check Manuscript.WithArea.partitions
#check Manuscript.WithArea.unique

-- §4.2, lines 829–842. Localizing stopping times for the generator tests
#print LocalMartingale
#check LocalTest.localizing_of_paths
#check localizing_mono
#check Manuscript.WithArea.polar_local

-- §4.3, lines 907–921. Fixed-frequency conditioning and the common realization
#check Manuscript.conditional_transform
#check Manuscript.transform_sign
#check Manuscript.realization

-- §5, lines 1120–1129. Common rotation and cancellation for the round metric
#check Manuscript.winding_transform
#check Manuscript.round_sign

-- §5, lines 1144–1148. Independent Brownian motions of arbitrary speeds
#check Manuscript.WithArea.unequal_speeds
#print Manuscript.perturbed
#print Speeds.Diffusion
#print Speeds.sphereGenerator
#print Speeds.torusSecond
#print Speeds.torusCov
#check Manuscript.WithArea.unequal_problem
#check Manuscript.WithArea.unequal_limit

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

-- Resolve all review links in the imported environment. The selection
-- range begins at the declaration name, after any doc comment.
open Lean in
run_elab do
  let env ← getEnv
  let review ← IO.FS.readFile "docs/REMAINING.md"
  for source in ["Manuscript.lean", "checks/Appendix.lean"] do
    for line in (← IO.FS.readFile source).splitOn "\n" do
      unless line.startsWith "#check " do continue
      let short := (line.drop 7).toString
      let name := ("FlagAreas." ++ short).toName
      let some i := env.getModuleIdxFor? name | throwError "missing {name}"
      unless (env.find? name).any (·.isTheorem) do throwError "{name} is not a theorem"
      let mod := env.header.moduleNames[i.toNat]!
      let some ranges ← findDeclarationRanges? name | throwError "no source for {name}"
      let loc := mod.toString.replace "." "/" ++ ".lean"
      let pos := ranges.selectionRange.pos.line
      if source == "Manuscript.lean" then
        let link := s!"[{short}](../{loc}#L{pos})"
        unless review.contains link do throwError "expected {link} in docs/REMAINING.md"
      else
        IO.println s!"SOURCE {short} {loc} {pos}"
