import Packing.Main

/-!
# A bound linear in `c`: definitions

`RankFn Z` is an integer valued matroid rank function on the finite subsets of `Z`.
Arcs are pairs `(t, h) : V × V` (tail, head).
For disjoint `S`, `W` an arc is *induced* by `(S, W)` if its head is in `S` and its tail is in `S ∪ W`.
-/

open Finset

namespace Lin

/-- Integer matroid rank functions on finite sets. -/
structure RankFn (Z : Type*) [DecidableEq Z] where
  /-- the rank -/
  r : Finset Z → ℤ
  empty : r ∅ = 0
  mono : ∀ {A B : Finset Z}, A ⊆ B → r A ≤ r B
  submod : ∀ A B : Finset Z, r (A ∩ B) + r (A ∪ B) ≤ r A + r B
  single : ∀ e : Z, r {e} ≤ 1

/-- `F` is independent for the rank function `ρ`. -/
def RankFn.Indep {Z : Type*} [DecidableEq Z] (ρ : RankFn Z) (F : Finset Z) : Prop :=
  ∀ A : Finset Z, ((F ∩ A).card : ℤ) ≤ ρ.r A

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The arc `(t, h)` is induced by the biset with inner set `S` and wall `W`. -/
def Ind (S W : Finset V) (a : V × V) : Prop := a.2 ∈ S ∧ a.1 ∈ S ∪ W

instance (S W : Finset V) (a : V × V) : Decidable (Ind S W a) := by unfold Ind; infer_instance

/-- `f(S, W) = κ (|S| - 1) + |W|`. -/
def bf (κ : ℕ) (S W : Finset V) : ℤ := (κ : ℤ) * ((S.card : ℤ) - 1) + W.card

/-- A family of bisets with pairwise disjoint nonempty inner sets that cover `V`, and `W` disjoint from `S` for every member. -/
structure IsPart (P : Finset (Finset V × Finset V)) : Prop where
  nonempty : ∀ X ∈ P, X.1.Nonempty
  disj : ∀ X ∈ P, Disjoint X.1 X.2
  pair : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X.1 Y.1
  cover : ∀ v : V, ∃ X ∈ P, v ∈ X.1

end Lin
