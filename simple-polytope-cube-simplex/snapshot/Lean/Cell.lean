import Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Kalai

/-- A simple cell is encoded by vertices, incidence rows (facets),
    the new facet across each pivot, and the resulting vertex. -/
structure Cell where
  V : Finset ℕ
  D : ℕ → Finset ℕ
  lab : ℕ → ℕ → ℕ
  go : ℕ → ℕ → ℕ

namespace Cell
open Finset

variable (P : Cell)

def L := P.V.biUnion P.D

def sub (i : ℕ) : Cell :=
  { P with V := P.V.filter (fun x => i ∈ P.D x), D := fun x => (P.D x).erase i }

def mass (s : Finset ℕ) := ∑ x ∈ s, wt (P.lab x) (P.D x)

def W := P.mass P.V

structure Valid (r : ℕ) : Prop where
  ne : P.V.Nonempty
  rank : ∀ x ∈ P.V, (P.D x).card = r
  inj : Set.InjOn P.D ↑P.V
  step : ∀ x ∈ P.V, ∀ i ∈ P.D x, P.lab x i ∉ P.D x ∧ P.go x i ∈ P.V ∧
    P.D (P.go x i) = insert (P.lab x i) ((P.D x).erase i)

/-- Every facet has a complementary facet, in terms of vertex sets. -/
def Cube : Prop :=
  ∀ i ∈ P.L, ∃ j ∈ P.L, ∀ x ∈ P.V, j ∈ P.D x ↔ i ∉ P.D x

variable {P} {r i j x : ℕ}

theorem row_sub (hx : x ∈ P.V) : P.D x ⊆ P.L :=
  subset_biUnion_of_mem P.D hx

@[simp] theorem mem_sub : x ∈ (P.sub i).V ↔ x ∈ P.V ∧ i ∈ P.D x :=
  mem_filter

@[simp] theorem mem_row_sub : j ∈ (P.sub i).D x ↔ j ≠ i ∧ j ∈ P.D x :=
  mem_erase

theorem mem_L : i ∈ P.L ↔ ∃ x ∈ P.V, i ∈ P.D x := mem_biUnion

end Cell
end Kalai
