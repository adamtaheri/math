import Alloc
open Alloc
def digit (s : String) : List Nat := s.toList.map (fun c => c.toNat - 48)
def decodeEdges : List Nat → Option (List Edge)
  | [] => some []
  | i::j::r =>
    if h : i < 8 ∧ j < 8 then (decodeEdges r).map ((⟨i,h.1⟩,⟨j,h.2⟩)::·)
    else none
  | [_] => none

def verify (s : String) : Bool := Id.run do
  let x::y::z::t := s.splitOn " " | return false
  let some e := decodeEdges (digit z) | return false
  let u := digit x
  let v := digit y
  let sets := t.map digit
  unless u.length == 8 && v.length == 8 && u.sum == 9 && v.sum == 9 &&
      decide e.Nodup && !e.isEmpty && !t.isEmpty && decide sets.Nodup &&
      sets.all (fun a => a.length == e.length) do return false
  return agree e (fun i => u[i.val]!) (fun j => v[j.val]!) (sets.map (e.zip ·))

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "file"
  let rows := (← IO.FS.readFile path).trimAscii.toString.splitOn "\n"
  let mut n := 0
  let mut amb := 0
  for r in rows do
    unless verify r do throw <| IO.userError s!"wrong {r}"
    let k := (r.splitOn " ").length - 3
    n := n+k
    if k > 1 then amb := amb+1
  unless rows.length == 66833 && n == 67174 do throw <| IO.userError "count"
  IO.println s!"PASS {rows.length} incidence keys, {n} allocations, {amb} ambiguous keys"
