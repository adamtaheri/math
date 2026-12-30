import Link
import RouteAll

/- The executable semantic checker has no blocked-prefix assumption. Its
   graph representation is independent of the compressed C++ input files.
   See Link.Covers for noncomputational premises on graph witnesses. -/
namespace MarriageChain.Nine.Semantic
open Link Engine
def test : Test := ⟨RouteAll.blocked, RouteAll.reject⟩
def verify (t : Tape) : Bool := check t.graph test t.head t.jobs

theorem excludes (t : Tape) (yes : verify t = true) :
    ¬ Exhaust.Reach (run t.graph test) (wiring t.graph test) root := safe yes

theorem walk {F : Caps.Limit} {s : Caps.Size} (sm : Caps.Small s F)
    (t : Tape) (k : Nat) (cv : Covers t k sm) (yes : verify t = true) :
    WalkBound k 420 :=
  Link.bound sm cv test yes

theorem maximum {F : Caps.Limit} {s : Caps.Size} (sm : Caps.Small s F)
    (data : Nat → Tape) (cv : ∀ k ≤ 72, Covers (data k) k sm)
    (yes : ∀ k ≤ 72, verify (data k) = true) : IsMaximum 420 := by
  have one (t) (lt : t ≤ 72) : WalkBound t 420 :=
    walk sm (data t) t (cv t lt) (yes t lt)
  exact exact_if_checked (fun t ht => one t (by omega)) (one _ (by omega)) (one _ (by omega))

/-- In cases already handled by rows alone. -/
def noJobs : Tape := ⟨[⟨false,0,fun _ => []⟩],[1],[]⟩
theorem trivialPass : verify noJobs = true := by decide +kernel

#print axioms excludes
#print axioms walk
#print axioms maximum

end MarriageChain.Nine.Semantic
