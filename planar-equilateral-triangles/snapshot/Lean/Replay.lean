import Lean
import Lean.Replay
open Lean

def main (mods : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut pending : Std.HashMap Name ConstantInfo := {}
  let mut deps : Array Import := #[]
  let mut theorems := 0
  for mod in mods do
    let (md, _) ← readModuleData (mod ++ ".olean")
    IO.println s!"{mod}   {md.constants.size} declarations"
    for d in md.imports do
      if !(mods.contains d.module.toString) && !deps.any (fun i => i.module == d.module) then
        deps := deps.push d
    for c in md.constants do
      if c.isUnsafe || c.isPartial then
        throw (IO.userError s!"unsafe/partial declaration {c.name}")
      if let .axiomInfo _ := c then throw (IO.userError s!"user axiom {c.name}")
      if let .thmInfo _ := c then theorems := theorems + 1
      if pending.contains c.name then throw (IO.userError s!"duplicate {c.name}")
      pending := pending.insert c.name c
  let env ← importModules deps {} 0
  for (n, _) in pending.toList do
    if env.contains n then throw (IO.userError s!"already in base {n}")
  let checked ← Lean.Environment.replay pending env
  for (n, _) in pending.toList do
    if !checked.contains n then throw (IO.userError s!"replay missed {n}")
  IO.println s!"Kernel replay passed for {mods.length} modules, {pending.size} declarations including {theorems} theorem declarations."

