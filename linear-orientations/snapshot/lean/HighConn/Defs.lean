import Packing.Conn

/-!
# Packing c-connected spanning subgraphs: definitions

Everything is phrased with finite vertex sets and cuts. `Packing.IsKConnected` is the usual notion of `k`-connectivity,
`Packing.col G χ j` the `j`-th colour class of an edge colouring `χ`, `Packing.Eo G F` the ordered pairs of adjacent vertices of `G`
that lie in no common member of the family `F`.
-/

open Finset Packing

namespace HighConn

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `H` restricted to `X` is `c`-connected, in cut form: `|X| ≥ c + 1`, and if no `H`-edge joins the nonempty disjoint parts `A, B ⊆ X`,
then at least `c` vertices of `X` lie outside `A ∪ B`. -/
def CC (c : ℕ) (H : SimpleGraph V) (X : Finset V) : Prop :=
  c + 1 ≤ X.card ∧ ∀ A B : Finset V, A.Nonempty → B.Nonempty → Disjoint A B → A ∪ B ⊆ X →
    (∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b) → c ≤ (X \ (A ∪ B)).card

open Classical in
/-- The maximal `c`-connected sets of `R` with at least `M` vertices. -/
noncomputable def members (c M : ℕ) (R : SimpleGraph V) : Finset (Finset V) :=
  univ.filter fun U => M ≤ U.card ∧ CC c R U ∧ ∀ U', CC c R U' → U ⊆ U' → U' = U

/-- Vertices of `X` in no member of `F`. -/
def loose (F : Finset (Finset V)) (X : Finset V) : Finset V := X.filter fun x => ∀ U ∈ F, x ∉ U

/-- Number of pieces of `R`: members plus vertices in no member. -/
noncomputable def q (c M : ℕ) (R : SimpleGraph V) : ℕ := (members c M R).card + (loose (members c M R) univ).card

open Classical in
/-- Number of vertex sets contained in some member. -/
noncomputable def cover (c M : ℕ) (R : SimpleGraph V) : ℕ :=
  (univ.filter fun Y : Finset V => ∃ U ∈ members c M R, Y ⊆ U).card

/-- Number of ordered pairs of `R`-adjacent vertices in no common member. -/
noncomputable def outside (c M : ℕ) (R : SimpleGraph V) : ℕ := (Eo R (members c M R)).card

/-- `R'` has a strictly larger key than `R`. -/
def KeyLT (c M : ℕ) (R R' : SimpleGraph V) : Prop :=
  cover c M R < cover c M R' ∨ (cover c M R = cover c M R' ∧ outside c M R < outside c M R')

/-- `R` and `R'` have the same key. -/
def KeyEQ (c M : ℕ) (R R' : SimpleGraph V) : Prop :=
  cover c M R = cover c M R' ∧ outside c M R = outside c M R'

/-- A colouring with `m + N + 1` colours: classes `0, …, m-1` are the finished classes, class `m + s` is the reserve class `R_s`, `s ≤ N`.
It is good if every finished class is `c`-connected. -/
def GoodSys (c m N : ℕ) (G : SimpleGraph V) (χ : Sym2 V → Fin (m + N + 1)) : Prop :=
  ∀ j < m, CC c (col G χ j) univ

/-- A good system whose sequence of keys of `R_0, …, R_N` is lexicographically largest. -/
def BestSys (c M m N : ℕ) (G : SimpleGraph V) (χ : Sym2 V → Fin (m + N + 1)) : Prop :=
  GoodSys c m N G χ ∧ ∀ χ' : Sym2 V → Fin (m + N + 1), GoodSys c m N G χ' → ∀ s ≤ N,
    (∀ t < s, KeyEQ c M (col G χ (m + t)) (col G χ' (m + t))) → ¬ KeyLT c M (col G χ (m + s)) (col G χ' (m + s))

end HighConn
