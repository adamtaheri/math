import Deep.Decision
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Candidate population processes before the support reduction -/
noncomputable section
namespace «GL».Unrestricted
open MeasureTheory Law Law.History
open scoped Classical ENNReal
variable {I : Type} [Fintype I]

abbrev PathSpace (I : Type) := ℕ → I → ℕ
abbrev Child (n : I → ℕ) := Σ i, Fin (n i)

def first (n : I → ℕ) : Set (PathSpace I) := {Z | Z 1 = n}
def tail (Z : PathSpace I) : PathSpace I := fun r => Z (r+1)
def total (n : I → ℕ) (z : Child n → PathSpace I) : PathSpace I :=
  fun r i => ∑ c, z c r i
def dies (I : Type) := {Z : PathSpace I | ∃ r, ∀ t, r ≤ t → Z t = 0}

def children (μ : I → Measure (PathSpace I)) (n : I → ℕ) :=
  Measure.pi (fun c : Child n => μ c.1)

omit [Fintype I] in
theorem dies_tail (Z : PathSpace I) : Z ∈ dies I ↔ tail Z ∈ dies I := by
  constructor
  · rintro ⟨r,hr⟩
    exact ⟨r,fun t ht => hr (t+1) (by omega)⟩
  · rintro ⟨r,hr⟩
    refine ⟨r+1,?_⟩
    rintro (_|t) ht
    · omega
    exact hr t (by omega)

theorem measurable_dies : MeasurableSet (dies I) := by
  simp only [dies, Set.setOf_exists, Set.setOf_forall]
  exact MeasurableSet.iUnion fun r => MeasurableSet.iInter fun t =>
    MeasurableSet.iInter fun _ => (measurable_pi_apply (X := fun _ : ℕ => I → ℕ) t)
      (measurableSet_singleton 0)

theorem measurable_first (n : I → ℕ) : MeasurableSet (first n) :=
  (measurable_pi_apply (X := fun _ : ℕ => I → ℕ) 1) (measurableSet_singleton n)

end «GL».Unrestricted
