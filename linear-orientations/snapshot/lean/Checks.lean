import Statements

/-!
# Axioms of all theorems

The commands below print the axioms of the main theorems and then go through every constant stored in the compiled modules of the
project. Compilation fails if one of them depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound`, if the project
declares an axiom, an `opaque`, `unsafe` or `partial` constant, an `implemented_by`/`extern` attribute, or if a statement in
`Statements.lean` mentions a constant of the project. (`_unsafe_rec` constants are written by the compiler for definitions by structural
recursion, and `T.ctorIdx` with the unsafe `T.ctorIdx._impl` for every inductive type `T` with several constructors; they are listed
separately. The kernel does not let a theorem refer to an unsafe constant.)
-/

open Lean Elab Command

#print axioms Packing.packing_general
#print axioms Packing.packing_harmonic
#print axioms Packing.packing_log
#print axioms Packing.packing_log_twelve
#print axioms Packing.packing
#print axioms Packing.packing_sqrt
#print axioms LowerBound.lower_bound_u
#print axioms LowerBound.lower_bound_one
#print axioms LowerBound.lower_bound
#print axioms LowerBound.lower_bound_all
#print axioms LowerBound.sixteen_seven
#print axioms LowerBound.no_linear_bound
#print axioms HighConn.packing_highConn
#print axioms HighConn.packing_highConn_eps
#print axioms HighConn.packing_highConn_one
#print axioms HighConn.packing_highConn_three
#print axioms HighConn.corollary_mathlib_only
#print axioms node_version_of_edmonds_fails
#print axioms node_version_of_edmonds_fails_paths
#print axioms ten_vertex_counterexample
#print axioms Lin.packing_linear_multi
#print axioms Lin.packing_linear
#print axioms Lin.tree_linear
#print axioms Lin.orientation_packing_multi
#print axioms Lin.orientation_packing
#print axioms Lin.orientation_linear
#print axioms Lin.rounding_gen
#print axioms Lin.exists_bases_gen
#print axioms Lin.packing_asymmetric
#print axioms Lin.trees_linear
#print axioms Lin.tree_linear_sharp
#print axioms Lin.trees_orientation_multi
#print axioms Lin.trees_orientation
#print axioms Lin.orientation_packing_sharp_multi
#print axioms Lin.orientation_packing_sharp
#print axioms Lin.orientation_sharp
#print axioms AllN.packing_linear
#print axioms AllN.packing_linear'
#print axioms AllN.packing_ceil
#print axioms Statements.orientation
#print axioms Statements.packing
#print axioms Statements.spanning_tree
#print axioms Statements.packing_absolute_constant
#print axioms Statements.packing_quadratic
#print axioms Statements.orientation_sixty
#print axioms Statements.orientation_packing
#print axioms Statements.spanning_tree_fifteen
#print axioms Statements.spanning_trees
#print axioms Statements.spanning_trees_orientation
#print axioms Statements.two_connected_packing
#print axioms Statements.no_constant_below_twelve_fifths
#print axioms Statements.sixteen_connected_without_seven
#print axioms Statements.highly_connected_packing
#print axioms Statements.highly_connected_packing_three
#print axioms Statements.directed_counterexample
#print axioms Statements.directed_counterexample_ten

def projectRoots : List Name := [`Packing, `LowerBound, `HighConn, `DirectedPacking, `Lin, `AllN, `Statements]

def mainStatements : List Name := [`Statements.orientation, `Statements.packing,
  `Statements.orientation_sixty, `Statements.orientation_packing, `Statements.spanning_tree_fifteen, `Statements.spanning_trees, `Statements.spanning_trees_orientation,
  `Statements.spanning_tree, `Statements.packing_absolute_constant, `Statements.packing_quadratic, `Statements.two_connected_packing, `Statements.no_constant_below_twelve_fifths,
  `Statements.sixteen_connected_without_seven, `Statements.highly_connected_packing, `Statements.highly_connected_packing_three,
  `Statements.directed_counterexample, `Statements.directed_counterexample_ten]

run_cmd liftCoreM do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut fail := false
  let mut all : Array Name := #[]
  for root in projectRoots do
    let mut kinds : Std.HashMap String Nat := {}
    let mut bad : Array (Name × Array Name) := #[]
    let mut odd : Array (Name × String) := #[]
    let mut inst : Array Name := #[]
    let mut aux : Array Name := #[]
    let mut mods : Array Name := #[]
    let mut n : Nat := 0
    for i in [0:env.header.moduleNames.size] do
      let m := env.header.moduleNames[i]!
      if m.getRoot == root then
        mods := mods.push m
        let d := env.header.moduleData[i]!
        for c in d.constants do
          let nm := c.name
          n := n + 1
          all := all.push nm
          let k := match c with
            | .axiomInfo _ => "axiom" | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .opaqueInfo _ => "opaque"
            | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
          kinds := kinds.insert k (kinds.getD k 0 + 1)
          if c.isUnsafe || c.isPartial then
            if nm.getString! == "_unsafe_rec" || (nm.getString! == "_impl" && nm.getPrefix.getString! == "ctorIdx") then aux := aux.push nm
            else odd := odd.push (nm, "unsafe/partial")
          if let some impl := Compiler.getImplementedBy? env nm then
            if nm.getString! == "ctorIdx" && impl == nm.str "_impl" && isInductiveCore env nm.getPrefix then aux := aux.push nm
            else odd := odd.push (nm, "implemented_by")
          if isExtern env nm then odd := odd.push (nm, "extern")
          if k == "axiom" || k == "opaque" || k == "quot" then odd := odd.push (nm, k)
          if Meta.isInstanceCore env nm then inst := inst.push nm
          let b := (← collectAxioms nm).filter (!std.contains ·)
          unless b.isEmpty do bad := bad.push (nm, b)
    logInfo m!"{root}: {mods.size} modules, {n} constants, kinds {kinds.toList}\nnon-standard axioms: {bad}\nspecial: {odd}\ninstances: {inst}\ncompiler-generated: {aux}"
    if n == 0 || !bad.isEmpty || !odd.isEmpty then fail := true
  for t in mainStatements do
    let some c := env.find? t | throwError "missing {t}"
    let b := c.type.getUsedConstants.filter all.contains
    logInfo m!"{t}: project constants in the statement: {b}"
    unless b.isEmpty do fail := true
  if fail then throwError "check failed"
