import LeanExport.Basic

open Lean

def main (args : List String) : IO Unit := do
  let output :: countFile :: fromArg :: toArg :: modules := args
    | throw (IO.userError "Expected a declaration manifest, count file, index range and modules")
  if modules.isEmpty then
    throw (IO.userError "Expected at least one Lean module")
  Lean.initSearchPath (← Lean.findSysroot)
  let imports : Array Import := modules.toArray.map fun module => { module := module.toName }
  -- Private imports include the bodies of declarations in module-system files,
  -- even when no public declaration depends on them.
  let env ← importModules imports {} (level := .private)
  let selectedModules := imports.foldl (fun names imp => names.insert imp.module) ({} : NameSet)
  let moduleNames := env.allImportedModuleNames
  for module in selectedModules do
    unless moduleNames.contains module do
      throw (IO.userError s!"Module was not loaded: {module}")
  let mut roots : Array Name := #[]
  for (name, decl) in env.constants do
    let .thmInfo _ := decl | continue
    let some idx := env.getModuleIdxFor? name | continue
    if selectedModules.contains moduleNames[idx.toNat]! then
      roots := roots.push name
  roots := roots.qsort Name.quickLt
  IO.FS.writeFile countFile (toString roots.size)
  let some first := fromArg.toNat?
    | throw (IO.userError s!"Invalid first theorem index: {fromArg}")
  let some last := if toArg == "-" then some roots.size else toArg.toNat?
    | throw (IO.userError s!"Invalid last theorem index: {toArg}")
  unless first ≤ last && last ≤ roots.size do
    throw (IO.userError s!"Invalid theorem range [{first}, {last}) for {roots.size} theorems")
  roots := roots.extract first last
  let expected ← LeanExport.M.run env do
    LeanExport.initState env
    LeanExport.dumpMetadata
    for name in roots do
      modify fun st => { st with noMDataExprs := {} }
      LeanExport.dumpConstant name
    let names := (← get).visitedNames
    roots.mapM fun name => do
      let some id := names[name]?
        | throw (IO.userError s!"Declaration was not exported: {name}")
      return Json.mkObj [("id", toJson id), ("name", toJson name.toString)]
  IO.FS.writeFile output (toJson expected).compress
