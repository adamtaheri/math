import Frontier.Processes

/-! # The canonical observed tree measure -/
noncomputable section
namespace «GL»
open MeasureTheory Finset Filter Topology Law
open scoped Classical
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

def Law.trees (L : Law I J) : I → Measure (History.Infinite I J) :=
  (exists_original L).choose

theorem Law.trees_spec (L : Law I J) (i : I) :
    BranchingMeasure (fun _ => L.b) L.p i (L.trees i) :=
  (exists_original L).choose_spec i

end «GL»
