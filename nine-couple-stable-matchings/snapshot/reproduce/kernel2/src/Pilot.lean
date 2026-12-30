import Semantic

/- Reification of the annotations in logs/trace62.txt. The graph is
   deliberately truncated at the last visited occurrence. Index 5 is
   unused. All score changes and guards on the path use Nat arithmetic.
   The proof concerns this graph. Identifying it as a cover of all
   qualifying cost-62 histories is a separate obligation. -/
namespace MarriageChain.Nine.Pilot
open Link Engine Semantic

def early : Graph :=
  [⟨false,421,fun _ => [⟨1,15,[[0,1],[2,3],[4,5],[6,7]],[]⟩]⟩,
   ⟨false,406,fun _ => [⟨2,40,[[4,8],[0,2],[1,3],[5,6]],[]⟩]⟩,
   ⟨false,366,fun _ => [⟨3,64,[[4,7],[8,5],[0,1],[2,3]],[]⟩]⟩,
   ⟨false,302,fun _ => [⟨4,40,[[4,6],[7,8]],[]⟩]⟩]

def sample (tail : Word) : Tape :=
  ⟨early ++ [⟨false,262,fun _ => [⟨6,54,tail,[]⟩]⟩,⟨false,0,fun _ => []⟩,⟨true,208,fun _ => []⟩],
   [2,2,0],[[2,2,2,0]]⟩

def k62 := sample [[4,5],[7,2],[8,3],[6,0]]

set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
theorem pass : verify k62 = true := by decide +kernel
theorem impossible :
    ¬ Exhaust.Reach (run k62.graph test) (wiring k62.graph test) root :=
  excludes k62 pass

theorem bound62 {F : Caps.Limit} {s : Caps.Size} (sm : Caps.Small s F)
    (cover : Covers k62 62 sm) : WalkBound 62 420 := walk sm k62 _ cover pass

theorem reject_arity : verify {k62 with head := [3,2,0]} = false := by decide +kernel
theorem reject_order : verify {k62 with jobs := [[0,2,2,2]]} = false := by decide +kernel
theorem reject_missing : verify {k62 with jobs := []} = false := by decide +kernel

/-- Same arities and tree structure. Cutting off the offending final
layer leaves a routable prefix and the verifier rejects the zero. -/
theorem reject_false_zero : verify (sample []) = false := by decide +kernel

#print axioms pass
#print axioms impossible
#print axioms bound62
#print axioms reject_arity
#print axioms reject_order
#print axioms reject_missing
#print axioms reject_false_zero
end MarriageChain.Nine.Pilot
