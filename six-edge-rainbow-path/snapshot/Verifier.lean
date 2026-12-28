import Cover
import Witness

/-!
A small proof language. A node is either a path witness or a list of covers,
followed in a fixed order by a proof for every still possible extension.
The parser is untrusted in the sense that any digit function at all suffices
for the soundness theorem. No external graph computation is a premise.
-/
namespace Rainbow6.Charge.Cert

def visit (b : Config) (d : Digits) : Nat → State → Nat → Option Nat
  | 0, _, _ => none
  | depth+1, s, i =>
    if d i == 0 then
      let vs := readList d (i+1)
      if bad b s vs.1 then some vs.2 else none
    else
      let rs := readRows d (d i) (i+1)
      if b.special < s.n && coverOK b s rs.1 && rs.1.all (attached s) then
        consume (visit b d depth) (branches s rs.1) rs.2
      else none

def verify (b : Config) (s : State) (data : String) : Bool :=
  let a := data.toUTF8
  let d := fun i : Nat => (a[i]?.getD 65).toNat - 65
  visit b d 30 s 0 == some a.size

theorem consumed {f : State → Nat → Option Nat} {ss : List State}
    {i j : Nat} (h : consume f ss i = some j) (s : State) (hs : s ∈ ss) :
    ∃ k l, f s k = some l := by
  induction ss generalizing i with
  | nil => simp at hs
  | cons t ts ih =>
    simp only [consume] at h
    cases ht : f t i with
    | none => simp [ht] at h
    | some m =>
      simp only [ht] at h
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨_,_,ht⟩
      · exact ih h hs

end Rainbow6.Charge.Cert

