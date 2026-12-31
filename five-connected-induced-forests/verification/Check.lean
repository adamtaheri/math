import Rotation
namespace Plane267
open Graph
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

def pairs (l : List Nat) : List (Nat × Nat) :=
  match l with
  | [] => []
  | a :: t => (a :: t).zip (t ++ [a])

def upper (u : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => (if u < a then 2^a else 0) ||| upper u t

def distinct : List Nat → Bool
  | [] => true
  | a :: t => !t.contains a && distinct t

def height (u : Nat) : Nat :=
  if u = 0 then 0 else if u = 4 then 1 else if u = 1 then 2
  else if u = 180 then 3 else if u = 2 then 4 else u + 5

def checkRow (u : Nat) : Bool :=
  let l := rot u
  decide (5 ≤ l.length) &&
  distinct l &&
  l.all (adj u) &&
  (upper u l == (edgeBits >>> (267 * u)) % 2^267) &&
  (u == 0 || l.any fun v => decide (height v < height u)) &&
  (pairs l).all fun p => (pairs (rot p.1)).contains (p.2,u)

def nDarts (r : Nat → List Nat) : Nat :=
  ((List.range 267).map fun u => (r u).length).sum

theorem checked : (List.range 267).all checkRow = true := by decide +kernel
theorem counted : nDarts rot = 1590 := by decide +kernel

#print axioms checked
#print axioms counted
end Plane267
