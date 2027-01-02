import FlagAreas
import Lean
open Lean
set_option maxHeartbeats 0
run_elab do
  let env ← getEnv
  let mut modules : NameSet := {}
  let mut names : Array Name := #[]
  let mut thms : Nat := 0
  let mut bad : Nat := 0
  let mut used : NameSet := {}
  for mod in env.header.moduleNames do
    if (`FlagAreas).isPrefixOf mod then modules := modules.insert mod
  for (name, info) in env.constants do
    let some i := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[i.toNat]!
    unless modules.contains mod do continue
    names := names.push name
    if info.isTheorem then thms := thms + 1
    let ax ← collectAxioms name
    for a in ax do
      used := used.insert a
      unless [`propext, `Classical.choice, `Quot.sound].contains a do
        bad := bad + 1
        logError m!"{mod}: {name} depends on {a}"
  logInfo m!"Modules including root: {modules.toList.length}; constants: {names.size}; theorem constants: {thms}; axioms: {used.toList}; violations: {bad}"
  -- An omitted import must not silently narrow the audit.
  for path in (← System.FilePath.walkDir "FlagAreas") do
    if path.extension == some "lean" then
      let mod := (String.intercalate "." (path.withExtension "").components).toName
      unless modules.contains mod do
        logError m!"{path} is missing from the FlagAreas import closure"
