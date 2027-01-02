import Lean.CoreM
import Lean.Replay

open Lean

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  withImportModules #[{module := `FlagAreas}] {} fun env => do
    let mut constants : Std.HashMap Name ConstantInfo := {}
    let mut external : NameSet := {}
    let mut modules := 0
    let mut skipped := 0
    let mut theorems := 0
    for mod in env.header.moduleNames, data in env.header.moduleData do
      unless (`FlagAreas).isPrefixOf mod do continue
      modules := modules + 1
      for i in data.imports do
        unless (`FlagAreas).isPrefixOf i.module do external := external.insert i.module
      for name in data.constNames, ci in data.constants do
        if ci.isUnsafe || ci.isPartial then
          if ci.isTheorem then throw (IO.userError s!"cannot replay theorem {name}")
          IO.println s!"Skipping unsafe/partial declaration {name}"
          skipped := skipped + 1
        if ci.isTheorem then theorems := theorems + 1
        constants := constants.insert name ci
    IO.println s!"Found {modules} modules, {constants.size} constants, {theorems} theorems, {skipped} unsafe/partial; {external.toList.length} external imports"
    (← IO.getStdout).flush
    withImportModules (external.toArray.map fun n => {module := n}) {} fun deps => do
      for mod in deps.header.moduleNames do
        if (`FlagAreas).isPrefixOf mod then throw (IO.userError s!"unexpected project module {mod}")
      IO.println "Replaying against external dependencies only"
      (← IO.getStdout).flush
      discard <| deps.toKernelEnv.replay constants
      IO.println "Kernel replay succeeded"
