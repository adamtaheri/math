import Std
/- A linear-time shape checker, independent of the graph and routing.
   Use with the record stream from check/decode.cpp. -/
namespace StreamCheck

@[inline] def word (b : ByteArray) (i : Nat) : Nat :=
  b[i]!.toNat + 256*(b[i+1]!.toNat + 256*(b[i+2]!.toNat + 256*b[i+3]!.toNat))

def feed (b : ByteArray) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, s, z => (s,z)
  | n+1, i, s, z =>
     let a := word b i
     feed b n (i+4) (if s ≤ 1 then 0 else s - 1 + (a-1)) (if a == 0 then z+1 else z)

def exactBytes (f : IO.FS.Stream) (n : Nat) : IO ByteArray := do
  let mut buf := ByteArray.empty
  while buf.size < n do
    let part ← f.read (n - buf.size).toUSize
    if part.isEmpty then throw <| IO.userError "short stream"
    buf := buf ++ part
  return buf

def record (f : IO.FS.Stream) : IO (Nat × Nat) := do
  let head ← exactBytes f 8
  let cnt := word head 0
  let positive := word head 4
  let mut pending := 2
  let mut zeroes := 0
  let mut rem := cnt
  while rem > 0 do
    let r := min rem 262144
    let b ← exactBytes f (4*r)
    let (s,z) := feed b r 0 pending zeroes
    pending := s
    zeroes := z
    rem := rem-r
  unless pending == 1 && positive + zeroes == cnt do
    throw <| IO.userError "invalid tree or count"
  return (cnt,zeroes)

def verify (f : IO.FS.Stream) : IO Unit := do
  let head ← exactBytes f 20
  let k := word head 4
  let jobs := word head 16
  unless word head 0 == 1245269297 && k ≤ 72 && word head 8 == 421 &&
      word head 12 == 15 && jobs > 0 do throw <| IO.userError "wrong header"
  let (a,j) ← record f
  unless j == jobs do throw <| IO.userError "job count"
  let mut n := 0
  let mut z := 0
  for _ in [:j] do
    let (x,y) ← record f
    n := n+x
    z := z+y
  unless (← f.read 1).isEmpty do throw <| IO.userError "trailing data"
  IO.println s!"PASS shape {k} split_words {a} jobs {jobs} visits {n} zeros {z} expanded {n-z}"

end StreamCheck

def main : IO Unit := do StreamCheck.verify (← IO.getStdin)
