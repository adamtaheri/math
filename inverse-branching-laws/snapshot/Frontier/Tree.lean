import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Infinite paths observed by finite cylinders -/

namespace «GL».Tree
open MeasureTheory Set
open scoped Classical
variable {X : ℕ → Type} (π : ∀ n, X (n+1) → X n)

/-- A coherent choice of one node at each finite level. -/
structure Path where
  atLevel : ∀ n, X n
  consistent : ∀ n, π n (atLevel (n+1)) = atLevel n

def cyl (n : ℕ) (t : X n) : Set (Path π) := {ω | ω.atLevel n = t}

instance : MeasurableSpace (Path π) :=
  MeasurableSpace.generateFrom {s | ∃ n t, s = cyl π n t}

theorem measurable_cyl (n : ℕ) (t : X n) : MeasurableSet (cyl π n t) :=
  MeasurableSpace.measurableSet_generateFrom ⟨n,t,rfl⟩

theorem measurable_path {α : Type} [MeasurableSpace α] {f : α → Path π}
    (hf : ∀ n t, MeasurableSet {x | (f x).atLevel n = t}) : Measurable f := by
  refine measurable_generateFrom ?_
  rintro s ⟨n,t,rfl⟩
  exact hf n t

end «GL».Tree
