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
  let mut origins : Array (Name × Name) := #[]
  let mut aux : Array Name := #[]
  let historyCode : Array Name := #[
    `«GL».Law.History._unsafe_rec, `«GL».Law.History.instFintype._unsafe_rec,
    `«GL».Law.History.survives._unsafe_rec, `«GL».Law.History.weight._unsafe_rec,
    `«GL».Law.History.restrict._unsafe_rec, `«GL».Law.History.path._unsafe_rec]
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
      -- The compiler emits executable companions to recursive definitions.
      -- Only the six expected partial runtime constants may be omitted.
      if mod == `Frontier.Paths && c.isPartial && !c.isUnsafe && historyCode.contains c.name then
        aux := aux.push c.name
        continue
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
      origins := origins.push (mod, c.name)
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
  unless aux.size == historyCode.size && historyCode.all (aux.contains ·) do
    throw <| IO.userError "Unexpected set of executable companions"
  for n in aux do
    if result.visited.contains n then throw <| IO.userError s!"Runtime dependency {n}"
  IO.println s!"Excluded {aux.size} compiler-generated runtime companions, none used in any proof."
  let target := `«GL».Excess.inverse20
  let some (.thmInfo _) := checked.toKernelEnv.find? target |
    throw <| IO.userError "Target theorem is absent"
  let (_, closure) := ((CollectAxioms.collect target).run checked).run {}
  let mut used := 0
  let mut represented : NameSet := {}
  for (mod,n) in origins do
    if closure.visited.contains n then
      used := used + 1
      represented := represented.insert mod
  for mod in args do
    unless represented.contains mod.toName do throw <| IO.userError s!"Unused module {mod}"
  IO.println s!"All {args.length} modules contribute to {target} ({used} referenced project declarations)."
  IO.println s!"Replayed {names.size} distinct declarations from {entries} entries in {args.length} modules ({thms} theorem entries including generated helpers)."
  IO.println s!"Transitive axioms of replayed declarations: {result.axioms}"
  IO.println "No project axioms. All logical declarations replayed."
