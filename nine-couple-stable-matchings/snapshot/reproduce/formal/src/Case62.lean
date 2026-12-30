import Dead
import Shape

/- The split [2,2,0] and the unique job [2,2,2,0] at cost 62.
   Finite shape, traversal and the blocked word are kernel-checked.
   Only the identification of the numerical survivors with that unary
   chain, and the graph-to-walk coverage, remain computational here. -/
namespace Case62
open Exhaust Port Dead
variable {X : Type}

/-- A blocked prefix is the only oracle needed here. -/
def one (next : X → List X) (stop : X → Bool) (z : X) [DecidableEq X] : Search X :=
  ⟨next, stop, fun i => decide (i=z)⟩

theorem record [DecidableEq X] {next : X → List X} {stop : X → Bool}
    {a b c d e z : X}
    (h₁ : next a = [b]) (h₂ : next b = [c]) (h₃ : next c = [d])
    (h₄ : next d = [e]) (h₅ : next e = [z])
    (q : ∀ x ∈ [a,b,c,d,e], stop x = false) :
    check (one next stop z) a [2,2,0] [[2,2,2,0]] = true := by
  simp only [List.forall_mem_cons] at q
  simp [check,Exhaust.read,one,h₁,h₂,h₃,h₄,h₅,q.1,q.2.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2.1,
    bundle,job]

theorem unary [DecidableEq X] {next : X → List X} {stop : X → Bool}
    {a b c d e z : X}
    (h₁ : next a = [b]) (h₂ : next b = [c]) (h₃ : next c = [d])
    (h₄ : next d = [e]) (h₅ : next e = [z])
    (q : ∀ x ∈ [a,b,c,d,e], stop x = false)
    (wire : X → Plan W) (grows : ∀ i j, j ∈ next i → ∃ r, wire j = wire i ++ r)
    (rest : Plan W) (wordAtZ : wire z = word k62 ++ rest) :
    ∃ R : Wiring (one next stop z), R.word = wire ∧ ¬ Reach _ R a := by
  have rejected : ∀ i, (one next stop z).blocked i = true → ¬ physical start (wire i) := by
    intro i h
    have eq : i=z := of_decide_eq_true h
    rw [eq,wordAtZ]
    exact dead62 rest
  let R : Wiring (one next stop z) := ⟨wire,grows,rejected⟩
  exact ⟨R,rfl,sound (routed R) (record h₁ h₂ h₃ h₄ h₅ q)⟩

#print axioms record
#print axioms unary
end Case62
