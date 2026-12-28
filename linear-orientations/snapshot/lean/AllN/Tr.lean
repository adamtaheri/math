import AllN.LemmaR

/-! # Split trees: definitions

A node carries its vertex set `X`, its graph `F`, the splitter `par` of its parent, its own splitter `i` and its value `v`.
`leaf`: every class is `c`-connected. `dead`: both parts of the chosen separation are small, everything in it is given up.
`one`: exactly the part `S` is big. `two`: both parts are big. -/

open Finset Packing HighConn

namespace AllN

variable {V : Type*} [Fintype V] [DecidableEq V]

structure Nd (V : Type*) where
  X : Finset V
  F : SimpleGraph V
  par : ℕ
  i : ℕ
  v : ℕ ×ₗ ℕ

inductive Tr (V : Type*)
  | leaf (n : Nd V)
  | dead (n : Nd V)
  | one (n : Nd V) (S T : Finset V) (t : Tr V)
  | two (n : Nd V) (S T : Finset V) (t r : Tr V)

/-- The edges of `F` handed to the part `S` of the separation `(S,T)`. -/
def sub (P : ℕ) (F : SimpleGraph V) (S T : Finset V) : SimpleGraph V where
  Adj u v := F.Adj u v ∧ u ∈ S ∧ v ∈ S ∧ ¬ (P < T.card ∧ u ∈ T ∧ v ∈ T)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, fun h' => h.2.2.2 ⟨h'.1, h'.2.2, h'.2.1⟩⟩⟩
  loopless := ⟨fun u h => F.loopless.irrefl u h.1⟩

/-- `(S,T)` is a small separation of `H` on `X`. -/
def IsSep (c : ℕ) (H : SimpleGraph V) (X S T : Finset V) : Prop :=
  S ∪ T = X ∧ (S \ T).Nonempty ∧ (T \ S).Nonempty ∧ (S ∩ T).card < c ∧ ∀ a ∈ S \ T, ∀ b ∈ T \ S, ¬ H.Adj a b

namespace Tr

def nd : Tr V → Nd V
  | leaf n => n
  | dead n => n
  | one n _ _ _ => n
  | two n _ _ _ _ => n

/-- the preorder key -/
def key : Tr V → List (ℕ ×ₗ ℕ)
  | leaf n => [n.v]
  | dead n => [n.v]
  | one n _ _ t => n.v :: key t
  | two n _ _ t r => n.v :: (key t ++ key r)

/-- class `j` is looked at and not bad -/
def Ngd (j : ℕ) (n : Nd V) : Prop := n.i ≠ n.par ∧ (j = n.par ∨ j < n.i)

def gd (j : ℕ) : Tr V → Prop
  | leaf _ => True
  | dead n => Ngd j n
  | one n _ _ _ => Ngd j n
  | two n _ _ _ _ => Ngd j n

/-- `Sub A t`: `A` is a subtree of `t` -/
inductive Sub : Tr V → Tr V → Prop
  | refl (t : Tr V) : Sub t t
  | one {A t : Tr V} (n : Nd V) (S T : Finset V) : Sub A t → Sub A (one n S T t)
  | left {A t : Tr V} (n : Nd V) (S T : Finset V) (r : Tr V) : Sub A t → Sub A (two n S T t r)
  | right {A r : Tr V} (n : Nd V) (S T : Finset V) (t : Tr V) : Sub A r → Sub A (two n S T t r)

end Tr

open Tr

/-- coloured pairs of `F` -/
noncomputable def cp {l : ℕ} (χ : Sym2 V → Fin l) (F : SimpleGraph V) (j : ℕ) : Finset (V × V) := by
  classical exact univ.filter fun e => (col F χ j).Adj e.1 e.2

/-- coloured pairs of `F` crossing `(S,T)` -/
noncomputable def xp {l : ℕ} (χ : Sym2 V → Fin l) (F : SimpleGraph V) (j : ℕ) (S T : Finset V) : Finset (V × V) :=
  (cp χ F j).filter fun e => (e.1 ∈ S \ T ∧ e.2 ∈ T \ S) ∨ (e.1 ∈ T \ S ∧ e.2 ∈ S \ T)

/-- pairs lost at the root of `t` -/
noncomputable def l0 {l : ℕ} (χ : Sym2 V → Fin l) (j : ℕ) : Tr V → Finset (V × V)
  | leaf _ => ∅
  | dead n => cp χ n.F j
  | one n S T _ => (cp χ n.F j).filter fun e => (e.1 ∈ T ∧ e.2 ∈ T) ∧ ¬ (e.1 ∈ S ∧ e.2 ∈ S)
  | two n S T _ _ => (cp χ n.F j).filter fun e => (e.1 ∈ T ∧ e.2 ∈ T) ∧ (e.1 ∈ S ∧ e.2 ∈ S)

open Classical in
/-- pairs of class `j` crossing in the zone of the root (the root is always included) -/
noncomputable def cr {l : ℕ} (χ : Sym2 V → Fin l) (j : ℕ) : Tr V → Finset (V × V)
  | leaf _ => ∅
  | dead _ => ∅
  | one n S T t => xp χ n.F j S T ∪ (if gd j t then ∅ else cr χ j t)
  | two n S T t r => xp χ n.F j S T ∪ ((if gd j t then ∅ else cr χ j t) ∪ (if gd j r then ∅ else cr χ j r))

open Classical in
/-- pairs of class `j` lost in the zone of the root -/
noncomputable def lo {l : ℕ} (χ : Sym2 V → Fin l) (j : ℕ) : Tr V → Finset (V × V)
  | leaf _ => ∅
  | dead n => l0 χ j (dead n)
  | one n S T t => l0 χ j (one n S T t) ∪ (if gd j t then ∅ else lo χ j t)
  | two n S T t r => l0 χ j (two n S T t r) ∪ ((if gd j t then ∅ else lo χ j t) ∪ (if gd j r then ∅ else lo χ j r))

open Classical in
noncomputable def zc {l : ℕ} (χ : Sym2 V → Fin l) (j : ℕ) (t : Tr V) : Finset (V × V) := if gd j t then ∅ else cr χ j t

open Classical in
noncomputable def zl {l : ℕ} (χ : Sym2 V → Fin l) (j : ℕ) (t : Tr V) : Finset (V × V) := if gd j t then ∅ else lo χ j t

open Classical in
/-- the highest nodes at which class `j` is looked at and good -/
noncomputable def fr (j : ℕ) : Tr V → Finset (Finset V)
  | leaf n => {n.X}
  | dead n => if gd j (dead n) then {n.X} else ∅
  | one n S T t => if gd j (one n S T t) then {n.X} else fr j t
  | two n S T t r => if gd j (two n S T t r) then {n.X} else fr j t ∪ fr j r

/-- the highest such nodes strictly below the root -/
noncomputable def fk (j : ℕ) : Tr V → Finset (Finset V)
  | leaf _ => ∅
  | dead _ => ∅
  | one _ _ _ t => fr j t
  | two _ _ _ t r => fr j t ∪ fr j r

open Classical in
/-- sum of `f` over all nonleaf nodes at which class `j` is looked at and good -/
noncomputable def osum (j : ℕ) (f : Tr V → ℕ) : Tr V → ℕ
  | leaf _ => 0
  | dead n => if gd j (dead n) then f (dead n) else 0
  | one n S T t => (if gd j (one n S T t) then f (one n S T t) else 0) + osum j f t
  | two n S T t r => (if gd j (two n S T t r) then f (two n S T t r) else 0) + (osum j f t + osum j f r)

/-- tokens at the root -/
noncomputable def tk (j : ℕ) (t : Tr V) : Finset V := loose (fk j t) t.nd.X

/-- the separation data at a split node -/
structure Sh (c P : ℕ) (n : Nd V) (S T : Finset V) : Prop where
  un : S ∪ T = n.X
  cap : (S ∩ T).card < c
  ne1 : (S \ T).Nonempty
  ne2 : (T \ S).Nonempty
  bigS : P < S.card

def shape (c P : ℕ) : Tr V → Prop
  | leaf _ => True
  | dead n => n.X.card ≤ 2 * P
  | one n S T t => Sh c P n S T ∧ T.card ≤ P ∧ t.nd.X = S ∧ t.nd.F = sub P n.F S T
  | two n S T t r => Sh c P n S T ∧ P < T.card ∧ t.nd.X = S ∧ t.nd.F = sub P n.F S T ∧ r.nd.X = T ∧ r.nd.F = sub P n.F T S

/-- everything that the counting needs to know about a node -/
structure Loc {l : ℕ} (c P : ℕ) (χ : Sym2 V → Fin l) (t : Tr V) : Prop where
  big : P < t.nd.X.card
  inX : ∀ u v, t.nd.F.Adj u v → u ∈ t.nd.X ∧ v ∈ t.nd.X
  cc : ∀ j < l, gd j t → CC c (col t.nd.F χ j) t.nd.X
  shape : shape c P t
  crit : ∀ j < l, gd j t → ∀ u v, (u, v) ∈ cr χ j t → ∃ S T, S ∪ T = t.nd.X ∧ (S ∩ T).card < c ∧ u ∈ S \ T ∧ v ∈ T \ S ∧
    ∀ a ∈ S \ T, ∀ b ∈ T \ S, (col t.nd.F χ j).Adj a b → a = u ∧ b = v

/-- all nodes of `t` are fine -/
def Ok {l : ℕ} (c P : ℕ) (χ : Sym2 V → Fin l) (t : Tr V) : Prop := ∀ A, Sub A t → Loc c P χ A

/-! ### numbers -/

/-- number of leaves -/
def ka : Tr V → ℕ
  | leaf _ => 1
  | dead _ => 0
  | one _ _ _ t => ka t
  | two _ _ _ t r => ka t + ka r

/-- number of dead nodes -/
def z0 : Tr V → ℕ
  | leaf _ => 0
  | dead _ => 1
  | one _ _ _ t => z0 t
  | two _ _ _ t r => z0 t + z0 r

/-- number of splits with two big parts -/
def nb : Tr V → ℕ
  | leaf _ => 0
  | dead _ => 0
  | one _ _ _ t => nb t
  | two _ _ _ t r => nb t + nb r + 1

/-- number of leaves containing `v` -/
def lv (v : V) : Tr V → ℕ
  | leaf n => if v ∈ n.X then 1 else 0
  | dead _ => 0
  | one _ _ _ t => lv v t
  | two _ _ _ t r => lv v t + lv v r

/-- number of splits with two big parts that both contain `v` -/
def bb (v : V) : Tr V → ℕ
  | leaf _ => 0
  | dead _ => 0
  | one _ _ _ t => bb v t
  | two _ S T t r => (if v ∈ S ∩ T then 1 else 0) + (bb v t + bb v r)

/-- number of deaths of `v` -/
def de (v : V) : Tr V → ℕ
  | leaf _ => 0
  | dead n => if v ∈ n.X then 1 else 0
  | one _ S T t => (if v ∈ T \ S then 1 else 0) + de v t
  | two _ _ _ t r => de v t + de v r

/-- total number of deaths -/
def dl (t : Tr V) : ℕ := ∑ v, de v t

/-- leaves plus deaths -/
def rh (t : Tr V) : ℕ := ka t + dl t

/-- the vertex sets of the leaves -/
def lf : Tr V → Finset (Finset V)
  | leaf n => {n.X}
  | dead _ => ∅
  | one _ _ _ t => lf t
  | two _ _ _ t r => lf t ∪ lf r

/-- number of splits both of whose parts have `rh > p` -/
def bg (p : ℕ) : Tr V → ℕ
  | leaf _ => 0
  | dead _ => 0
  | one _ _ _ t => bg p t
  | two _ _ _ t r => (if p < rh t ∧ p < rh r then 1 else 0) + (bg p t + bg p r)

/-- a light part of a split with two big parts, with `rh ≤ p`: the left one if possible -/
def SP (p : ℕ) (R : Tr V) (w : V) (D : Tr V) : Prop :=
  ∃ n S T t r, Sub (two n S T t r) R ∧ w ∈ S ∩ T ∧ ((D = t ∧ rh t ≤ p) ∨ (D = r ∧ ¬ rh t ≤ p ∧ rh r ≤ p))

/-- `(v,w)` is excluded -/
def Ex (p : ℕ) (R : Tr V) (J : Finset V) (v w : V) : Prop :=
  (v ∉ J ∧ 1 ≤ bb v R) ∨ (w ∈ J ∧ ∃ D, SP p R w D ∧ v ∈ D.nd.X)

open Classical in
/-- adjacent pairs that are not excluded and lie in no common leaf -/
noncomputable def Out (G : SimpleGraph V) (p : ℕ) (R : Tr V) (J : Finset V) : Finset (V × V) :=
  univ.filter fun e => G.Adj e.1 e.2 ∧ ¬ Ex p R J e.1 e.2 ∧ ∀ L ∈ lf R, ¬ (e.1 ∈ L ∧ e.2 ∈ L)

end AllN
