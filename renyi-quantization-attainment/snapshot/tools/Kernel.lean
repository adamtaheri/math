import Lean.Replay
import Lean.Util.CollectAxioms

/- Independent local-only verification using the Lean 4.24 kernel.
   The input lists *all* local object files and all allowed direct Mathlib imports.
   No local file enters the base environment. -/
open Lean

def words (path : String) : IO (Array Name) := do
  return ((← IO.FS.readFile path).splitOn "\n").toArray.filterMap fun s =>
    if s.trim.isEmpty then none else some s.trim.toName

def identical (c d : ConstantInfo) : Bool :=
  c.name == d.name && c.levelParams == d.levelParams && c.type.equal d.type &&
  match c, d with
  | .thmInfo t, .thmInfo u => t.value.equal u.value
  | .defnInfo t, .defnInfo u => t.value.equal u.value
  | _, _ => false

def main (args : List String) : IO Unit := do
  let root :: externalFile :: localFile :: checks := args
    | throw <| IO.userError "arguments required"
  initSearchPath (← findSysroot)
  let externalMods ← words externalFile
  let localMods ← words localFile
  let base ← importModules (externalMods.map fun n => {module := n}) {}
  IO.println s!"Trusted base has {base.header.moduleNames.size} modules"
  let mut entries : Std.HashMap Name ConstantInfo := {}
  let mut copies := 0
  for m in localMods do
    if base.header.moduleNames.contains m then throw <| IO.userError s!"base contains {m}"
    let file := System.FilePath.mk root / s!"{m}.olean"
    let (data,_) ← readModuleData file
    if data.isModule || data.constNames != data.constants.map (·.name) then
      throw <| IO.userError s!"unexpected local object format in {m}"
    for i in data.imports do
      unless localMods.contains i.module || base.header.moduleNames.contains i.module do
        throw <| IO.userError s!"unlisted import {i.module} by {m}"
    for c in data.constants do
      if c.isUnsafe || c.isPartial || c.type.hasSorry || (c.value? true).any Expr.hasSorry then
        throw <| IO.userError s!"unsafe, partial or unfinished {c.name}"
      match c with
      | .thmInfo _ | .defnInfo _ => pure ()
      | _ => throw <| IO.userError s!"not a theorem or definition {c.name}"
      if base.contains c.name then throw <| IO.userError s!"shadowing {c.name}"
      if let some prev := entries.get? c.name then
        unless identical c prev do throw <| IO.userError s!"inconsistent duplicate {c.name}"
        copies := copies + 1
        IO.println s!"Identical duplicate {c.name} in {m}"
      entries := entries.insert c.name c
  let checked ← base.replay entries
  let mut nThm := 0
  let mut axState : CollectAxioms.State := {}
  for (n,c) in entries do
    let some d := checked.find? n | throw <| IO.userError s!"missing {n}"
    unless identical c d do throw <| IO.userError s!"different declaration {n}"
    if let .thmInfo _ := c then nThm := nThm + 1
    axState := (((CollectAxioms.collect n).run checked).run axState).2
  for n in axState.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do
      throw <| IO.userError s!"forbidden axiom {n}"
  IO.println s!"Axioms across all local declarations {axState.axioms}"
  IO.println s!"{localMods.size} local modules, {entries.size} distinct declarations, {copies} duplicates"
  IO.println s!"Rechecked types, universes and bodies of {nThm} theorems and {entries.size - nThm} definitions"
  for target in checks do
    let n := target.toName
    let some (.thmInfo t) := entries.get? n | throw <| IO.userError s!"absent target {n}"
    let broken := entries.insert n (.thmInfo {t with value := mkConst `True.intro})
    let rejected ← try
        let _ ← base.replay broken
        pure false
      catch e =>
        IO.println s!"Expected negative control for {n} — {e}"
        pure <| (e.toString.splitOn s!"declaration type mismatch, '{n}'").length > 1
    unless rejected do throw <| IO.userError s!"wrong corruption result {n}"
  IO.println "LOCAL KERNEL REPLAY PASSED"
