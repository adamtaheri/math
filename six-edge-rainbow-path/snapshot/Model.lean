import Base
import SpeedCore

namespace Rainbow6.Charge.Cert

variable {V C : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable [DecidableEq C] (col : V → V → C)

structure Real (b : Config) (s : State) (v : Nat → V) (c : Nat → C) : Prop where
  injV : ∀ i j, i < s.n → j < s.n → v i = v j → i = j
  injC : ∀ i j, i < s.k → j < s.k → c i = c j → i = j
  edges : ∀ i j r, (i,j,r) ∈ s.es → i < s.n ∧ j < s.n ∧ r < s.k ∧
    G.Adj (v i) (v j) ∧ col (v i) (v j) = c r
  need : ∀ i, i < s.n → b.need i ≤ G.degree (v i)
  ban : ∀ w : List V, w.length = 7 ∨ (w.head? = some (v 0) ∧ w.length = b.len + 1) →
    ¬ Rainbow G col w

def Unseen (b : Config) (s : State) : Prop :=
  ∀ v c, ¬ Real G col b s v c

end Rainbow6.Charge.Cert
