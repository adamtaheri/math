import Mathlib

/-!
# Packing 2-connected spanning subgraphs: basic definitions

Everything is phrased with finite sets of vertices and cuts; no walks or paths are needed.
-/

open Finset

namespace Packing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Good H X`: the graph `H` restricted to `X` is an edge (`|X| = 2`) or 2-connected (`|X| ≥ 3`), in cut form:
whenever `X` minus at most one vertex is split into two nonempty parts, some `H`-edge joins the parts. -/
def Good (H : SimpleGraph V) (X : Finset V) : Prop :=
  2 ≤ X.card ∧ ∀ A B : Finset V, A.Nonempty → B.Nonempty → Disjoint A B → A ∪ B ⊆ X →
    (X \ (A ∪ B)).card ≤ 1 → ∃ a ∈ A, ∃ b ∈ B, H.Adj a b

open Classical in
/-- The blocks of `H[X]`: maximal good subsets of `X`. Vertices of `X` isolated in `H[X]` lie in no block. -/
noncomputable def blocks (H : SimpleGraph V) (X : Finset V) : Finset (Finset V) :=
  X.powerset.filter fun Y => Good H Y ∧ ∀ Z, Z ⊆ X → Good H Z → Y ⊆ Z → Z = Y

/-- A forest-like family of sets (the incidence graph is a forest). -/
def Forest (F : Finset (Finset V)) : Prop :=
  (∀ D ∈ F, 2 ≤ D.card) ∧ ∀ S ⊆ F, S.Nonempty → ∑ D ∈ S, D.card + 1 ≤ (S.biUnion id).card + S.card

/-- Members of `F` inside `A`. -/
def inside (F : Finset (Finset V)) (A : Finset V) : Finset (Finset V) := F.filter (· ⊆ A)

/-- Vertices of `A` in no member of `F` that is inside `A`. -/
def iso (F : Finset (Finset V)) (A : Finset V) : Finset V := A.filter fun x => ∀ D ∈ inside F A, x ∉ D

/-- Number of pieces of `F` inside `A`: members plus isolated vertices. -/
def pieces (F : Finset (Finset V)) (A : Finset V) : ℕ := (inside F A).card + (iso F A).card

/-- trees + pieces of `F` inside `A`, where trees `= |A| - ∑ (|D| - 1)`. -/
def pot (F : Finset (Finset V)) (A : Finset V) : ℤ :=
  (A.card : ℤ) - ∑ D ∈ inside F A, (D.card : ℤ) + (inside F A).card + pieces F A

open Classical in
/-- Ordered pairs of vertices of `X` that are adjacent in `M`. -/
noncomputable def opairs (M : SimpleGraph V) (X : Finset V) : Finset (V × V) :=
  (X ×ˢ X).filter fun e => M.Adj e.1 e.2

open Classical in
/-- Degree of `x` in `M[X]`. -/
noncomputable def degIn (M : SimpleGraph V) (X : Finset V) (x : V) : ℕ := (X.filter fun y => M.Adj x y).card

/-- `M` is critical over `Q` on `X`: no `M`-edge inside `X` has its ends in a common good set of `Q` plus the other `M`-edges. -/
def Critical (Q M : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, M.Adj u v → ∀ Z ⊆ X, u ∈ Z → v ∈ Z → ¬ Good (Q ⊔ M.deleteEdges {s(u, v)}) Z

/-! ### The refinement attached to a sequence of graphs `H 0, …, H (l-1)` -/

open Classical in
/-- The first class that is not good on some member of `P`; `l` if there is none. -/
noncomputable def cls (H : ℕ → SimpleGraph V) (l : ℕ) (P : Finset (Finset V)) : ℕ :=
  if h : ∃ j, j < l ∧ ∃ X ∈ P, ¬ Good (H j) X then Nat.find h else l

open Classical in
/-- One refinement step. -/
noncomputable def step (H : ℕ → SimpleGraph V) (l : ℕ) (P : Finset (Finset V)) : Finset (Finset V) :=
  if cls H l P < l then P.biUnion fun X => blocks (H (cls H l P)) X else P

/-- The refinement sequence. -/
noncomputable def fam (H : ℕ → SimpleGraph V) (l : ℕ) : ℕ → Finset (Finset V)
  | 0 => {univ}
  | i + 1 => step H l (fam H l i)

/-- Ordered pairs of distinct vertices lying in a common member. -/
def cov (P : Finset (Finset V)) : Finset (V × V) :=
  univ.filter fun e => e.1 ≠ e.2 ∧ ∃ D ∈ P, e.1 ∈ D ∧ e.2 ∈ D

/-- A bound for the length of the refinement sequence. -/
def len (V : Type*) [Fintype V] : ℕ := Fintype.card V ^ 2

/-- The final family: the chunks. -/
noncomputable def chunks (H : ℕ → SimpleGraph V) (l : ℕ) : Finset (Finset V) := fam H l (len V)

/-- Colour classes of an edge colouring of `G`. -/
def col (G : SimpleGraph V) {l : ℕ} (χ : Sym2 V → Fin l) (j : ℕ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (χ s(u, v) : ℕ) = j
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

/-- Level `i` of the key of a sequence of graphs. -/
noncomputable def key (H : ℕ → SimpleGraph V) (l i : ℕ) : ℕ × ℕ :=
  (cls H l (fam H l i), (cov (fam H l (i + 1))).card)

/-- `χ` has a lexicographically largest key: no colouring has a larger key. -/
def Best (G : SimpleGraph V) {l : ℕ} (χ : Sym2 V → Fin l) : Prop :=
  ∀ χ' : Sym2 V → Fin l, ∀ m,
    (∀ i < m, key (col G χ') l i = key (col G χ) l i) →
      ¬ ((key (col G χ) l m).1 < (key (col G χ') l m).1 ∨
        ((key (col G χ) l m).1 = (key (col G χ') l m).1 ∧ (key (col G χ) l m).2 < (key (col G χ') l m).2))

open Classical in
/-- The refinement sequence as seen by class `j`: jump to `fam (i+1)` when class `j` is good there for a visible reason. -/
noncomputable def cfam (H : ℕ → SimpleGraph V) (l j : ℕ) : ℕ → Finset (Finset V)
  | 0 => {univ}
  | i + 1 => if j < cls H l (fam H l (i + 1)) ∨ cls H l (fam H l i) = j then fam H l (i + 1) else cfam H l j i

/-! ### Abstract refinement sequences (no graphs) -/

/-- A sequence of forest-like families, each refining the previous one, starting from the whole vertex set. -/
structure Hier (V : Type*) [Fintype V] [DecidableEq V] where
  P : ℕ → Finset (Finset V)
  zero : P 0 = {univ}
  forest : ∀ i, Forest (P i)
  refine : ∀ i, ∀ D ∈ P (i + 1), ∃ X ∈ P i, D ⊆ X

namespace Hier
variable (T : Hier V) (N : ℕ)

/-- vertices in no chunk -/
def I : Finset V := iso (T.P N) univ

/-- pieces of the final family inside `X` -/
def rho (X : Finset V) : ℕ := pieces (T.P N) X

/-- `x` gets isolated inside `X` at some level `< N`: some member `A ⊆ X` of some `P i` contains `x`, but no member of `P (i+1)`
inside `A` does. -/
def Drops (X : Finset V) (x : V) : Prop :=
  ∃ i, i < N ∧ ∃ A ∈ T.P i, A ⊆ X ∧ x ∈ iso (T.P (i + 1)) A

open Classical in
/-- special vertices: in a chunk, but isolated somewhere along the refinement -/
noncomputable def special : Finset V := univ.filter fun v => v ∉ T.I N ∧ T.Drops N univ v

open Classical in
/-- vertices in at least two chunks, and special vertices -/
noncomputable def R : Finset V :=
  univ.filter fun v => v ∉ T.I N ∧ (2 ≤ ((T.P N).filter fun D => v ∈ D).card ∨ T.Drops N univ v)

end Hier

open Classical in
/-- Ordered pairs of adjacent vertices lying in no common member of `K`. -/
noncomputable def Eo (G : SimpleGraph V) (K : Finset (Finset V)) : Finset (V × V) :=
  univ.filter fun e => G.Adj e.1 e.2 ∧ ¬ ∃ D ∈ K, e.1 ∈ D ∧ e.2 ∈ D

open Classical in
/-- The ordered pairs `(v, w)` of `Eo` that are not excluded: `v ∉ R`, and no pair `(w, D) ∈ S` has `v ∈ D`. -/
noncomputable def kept (G : SimpleGraph V) (K : Finset (Finset V)) (R : Finset V) (S : Finset (V × Finset V)) :
    Finset (V × V) :=
  (Eo G K).filter fun e => e.1 ∉ R ∧ ¬ ∃ s ∈ S, s.1 = e.2 ∧ e.1 ∈ s.2

/-- `G` is `k`-connected: more than `k` vertices, and deleting fewer than `k` vertices leaves a connected graph. -/
def IsKConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ W : Finset V, W.card < k → (G.induce {v | v ∉ W}).Connected

end Packing
