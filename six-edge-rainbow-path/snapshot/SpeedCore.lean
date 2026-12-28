import Init

/-!
# Certificate data and evaluation

The computational part of the verifier uses the Lean standard library.
Graph-theoretic soundness is proved separately.
-/
namespace Rainbow6.Charge.Cert

abbrev Edge := Nat × Nat × Nat

structure Config where
  len : Nat
  special : Nat
deriving Repr

def Config.need (b : Config) (x : Nat) : Nat :=
  if x = 0 then 7 else if x = b.special then 6 else 4

structure State where
  n : Nat
  k : Nat
  es : List Edge
deriving Repr

def State.add (s : State) (x y c : Nat) : State :=
  ⟨max s.n (y+1), max s.k (c+1), (x,y,c)::s.es⟩

def path4 : State := ⟨5,4,[(0,1,0),(1,2,1),(2,3,2),(3,4,3)]⟩
def path5 : State := ⟨6,5,[(0,1,0),(1,2,1),(2,3,2),(3,4,3),(4,5,4)]⟩
def pathC : State := ⟨6,5,[(5,0,4),(0,1,0),(1,2,1),(2,3,2),(3,4,3)]⟩
def spoke : State := ⟨2,1,[(0,1,0)]⟩

/-- At vertex x the proposed cover lists possible targets and possible colors. -/
structure Row where
  x : Nat
  ys : List Nat
  cs : List Nat
deriving Repr, DecidableEq

def Row.cost (r : Row) : Nat := r.ys.length + r.cs.length

def Row.bounded (s : State) (r : Row) : Bool :=
  decide (r.x < s.n) && ((r.ys.all fun y => decide (y < s.n)) &&
    (r.cs.all fun z => decide (z < s.k)))

/-- A realized edge in the state, in either orientation. -/
def coverEdge (s : State) (x y : Nat) : Bool :=
  s.es.any fun e =>
    (e.1 == x && e.2.1 == y) || (e.1 == y && e.2.1 == x)

/-- Each represented internal edge is counted in both directions. -/
def coverArcs (s : State) (xs : List Nat) : Nat :=
  (xs.map fun x => xs.countP (coverEdge s x)).sum

/-- Either an individual row is too small or the total cost contradicts
the strict deletion inequality on the row vertices. -/
def coverOK (b : Config) (s : State) (rs : List Row) : Bool :=
  let xs := rs.map Row.x
  rs.all (Row.bounded s) && (decide xs.Nodup && (!rs.isEmpty &&
    ((rs.any fun r => decide (r.cost < b.need r.x)) ||
      decide (2 * (rs.map Row.cost).sum ≤ 6 * rs.length + coverArcs s xs))))

abbrev Digits := Nat → Nat

def readList (d : Digits) (i : Nat) : List Nat × Nat :=
  let n := d i
  ((List.range n).map fun a => d (i+1+a), i+1+n)

def readRows (d : Digits) : Nat → Nat → List Row × Nat
  | 0, i => ([],i)
  | n+1, i =>
    let ys := readList d (i+1)
    let cs := readList d ys.2
    let tail := readRows d n cs.2
    (⟨d i, ys.1, cs.1⟩ :: tail.1,tail.2)

/-- Every already realized neighbor must be among the covered targets. -/
def attached (s : State) (r : Row) : Bool :=
  s.es.all fun e =>
    (!(e.1 == r.x) || r.ys.contains e.2.1) &&
    (!(e.2.1 == r.x) || r.ys.contains e.1)

def openColor (s : State) (x y z : Nat) : Bool :=
  s.es.all fun e => !(e.2.2 == z) ||
    (!(e.1 == x) && !(e.2.1 == x) && !(e.1 == y) && !(e.2.1 == y))

def branches (s : State) (rs : List Row) : List State :=
  rs.flatMap fun r =>
    (List.range (s.n+1)).flatMap fun y =>
      if y == r.x || r.ys.contains y then [] else
        ((List.range (s.k+1)).filter fun z =>
          !(r.cs.contains z) && openColor s r.x y z).map fun z => s.add r.x y z

def consume (check : State → Nat → Option Nat) : List State → Nat → Option Nat
  | [], i => some i
  | s :: ss, i =>
    match check s i with
    | none => none
    | some j => consume check ss j

end Rainbow6.Charge.Cert

namespace Rainbow6.Charge.Cert.Speed
open Rainbow6.Charge.Cert

def tag (i j z : Nat) := Nat.add i (Nat.add (Nat.shiftLeft z 4) (Nat.shiftLeft j 8))

def table : List Edge → Nat
  | [] => 0
  | (i,j,z) :: es =>
    if Nat.ble i 15 && Nat.ble j 15 && Nat.ble z 15 then
      Nat.lor (Nat.shiftLeft 1 (tag i j z))
        (Nat.lor (Nat.shiftLeft 1 (tag j i z)) (table es))
    else table es

def test (edges : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, w, vs, _ => !(Nat.testBit vs (Nat.mod w 16))
  | n+1, w, vs, cs =>
    let i := Nat.mod w 16
    let z := Nat.mod (Nat.shiftRight w 4) 16
    Nat.testBit edges (Nat.mod w 4096) &&
      !Nat.testBit vs i && !Nat.testBit cs z &&
      test edges n (Nat.shiftRight w 8)
        (Nat.lor vs (Nat.shiftLeft 1 i)) (Nat.lor cs (Nat.shiftLeft 1 z))

def blocked (b : Config) (s : State) (w len : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.mod w 16) 1) s.n &&
  (len == 6 || (len == b.len && Nat.mod w 16 == 0)) &&
    test (table s.es) len w 0 0

def d (data : Nat) (i : Nat) : Nat := Nat.mod (Nat.shiftRight data (Nat.mul 8 i)) 256
/-- The zero byte is a reference to an already proved child state. -/
def refOK (children : List State) (idx : Nat) (s : State) : Bool :=
  match children[idx]? with
  | none => false
  | some t => s.n == t.n && s.k == t.k && s.es == t.es

def check (b : Config) (children : List State) (data : Nat) : Nat → State → Nat → Option Nat
  | 0, _, _ => none
  | depth+1, s, i =>
    let kind := d data i
    if kind == 0 then
      if refOK children (d data (i+1)) s then some (i+2) else none
    else if Nat.ble 128 kind then
      let w := Nat.mod (Nat.shiftRight data (Nat.mul 8 (Nat.add i 1))) 72057594037927936
      if blocked b s w (Nat.sub kind 128) then some (Nat.add i 8) else none
    else
      let rs := readRows (d data) kind (i+1)
      if b.special < s.n && coverOK b s rs.1 && rs.1.all (attached s) then
        consume (check b children data depth) (branches s rs.1) rs.2
      else none


end Rainbow6.Charge.Cert.Speed
