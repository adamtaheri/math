import Lean.Replay
import Lean.Util.CollectAxioms
import Lean.Util.Path

/-! Independent project audit. Start with the public Mathlib release alone.
Read the freshly built proof modules as data and submit each declaration
to the Lean 4.24.0 kernel. No project module is imported as trusted code.
The command line names the proof modules in dependency order. -/
open Lean

private def sameContent (a b : ConstantInfo) : Bool :=
  a.type == b.type && a.levelParams == b.levelParams && a.value? true == b.value? true

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw <| IO.userError "No modules given"
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Mathlib}] {}
  let mut checked := base
  let mut available := base.header.moduleNames
  let mut names : Array Name := #[]
  let mut entries := 0
  let mut thms := 0
  for m in args do
    let mod := m.toName
    if available.contains mod then throw <| IO.userError s!"Module already loaded {mod}"
    let (data, _) ← readModuleData (← findOLean mod)
    for dep in data.imports do
      unless available.contains dep.module do
        throw <| IO.userError s!"Unexpected import {dep.module} in {mod}"
    available := available.push mod
    let mut batch : Std.HashMap Name ConstantInfo := {}
    for c in data.constants do
      entries := entries + 1
      if c.isUnsafe || c.isPartial then throw <| IO.userError s!"Unsafe or partial declaration {c.name}"
      if let .axiomInfo _ := c then throw <| IO.userError s!"Project axiom {c.name}"
      if let .quotInfo _ := c then throw <| IO.userError s!"Unexpected primitive {c.name}"
      if let .thmInfo _ := c then thms := thms + 1
      if (base.toKernelEnv.find? c.name).isSome then throw <| IO.userError s!"Shadowed library constant {c.name}"
      if let some prev := (checked.toKernelEnv.find? c.name).orElse (fun _ => batch[c.name]?) then
        unless sameContent prev c do throw <| IO.userError s!"Conflicting duplicate {c.name}"
        IO.println s!"Repeated generated declaration {c.name} in {mod}, identical type, value and parameters."
        continue
      batch := batch.insert c.name c
      names := names.push c.name
    checked ← (Environment.ofKernelEnv checked.toKernelEnv).replay batch
    for (n, c) in batch do
      let some d := checked.toKernelEnv.find? n | throw <| IO.userError s!"Missing replayed declaration {n}"
      unless sameContent c d do throw <| IO.userError s!"Replayed content mismatch {n}"
    IO.println s!"{mod}: {batch.size} new kernel declarations from {data.constants.size} entries."
  if thms == 0 then throw <| IO.userError "No theorems found"
  let walk : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, result) := (walk.run checked).run {}
  for ax in result.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throw <| IO.userError s!"Unexpected axiom {ax}"
  IO.println s!"Replayed {names.size} distinct declarations from {entries} entries in {args.length} modules ({thms} theorem entries including generated helpers)."
  IO.println s!"Transitive axioms of replayed declarations: {result.axioms}"
  IO.println "No project axioms, unsafe or partial declarations."
