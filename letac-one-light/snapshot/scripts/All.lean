import Letac
import Lean.Util.CollectAxioms
import Lean.Elab.Command
/-!
Check every visible constant originating in a Letac module. Counts include
generated declarations and helper lemmas. This audit only reads the
environment and runs separately from the mathematical development.
-/
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  let mut used : NameSet := {}
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx]!
    unless (`Letac).isPrefixOf mod do continue
    if info.isTheorem then theorems := theorems + 1
    if let .axiomInfo _ := info then throwError "Additional assumption {name}"
    for ax in ← collectAxioms name do
      used := used.insert ax
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{name} uses {ax}"
    checked := checked + 1
  if checked == 0 || theorems == 0 then throwError "No project theorems found"
  logInfo m!"{checked} declarations ({theorems} theorems), depending on {used.toList}"
