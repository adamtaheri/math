import Charge

namespace Rainbow6.Charge
open Finset

variable {V C : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable [DecidableEq C] (col : V → V → C)

/-- The vertices are listed in order, with distinct vertices and edge colors. -/
def Rainbow (vs : List V) : Prop :=
  vs.Nodup ∧ vs.IsChain G.Adj ∧ (List.zipWith col vs vs.tail).Nodup

structure Ground : Prop where
  minDegree : ∀ x, 4 ≤ G.degree x
  proper : ∀ v x y, G.Adj v x → G.Adj v y → col v x = col v y → x = y
  symm : ∀ v x, G.Adj v x → col v x = col x v
  noSix : ∀ v a b c d e f, ¬ Rainbow G col [v,a,b,c,d,e,f]
  forest : ∀ S : Finset V, S.Nonempty → (∀ x ∈ S, G.degree x = 4) →
    ∃ x ∈ S, (G.neighborFinset x ∩ S).card ≤ 1

structure Minimal : Prop extends Ground G col where
  cut : ∀ S : Finset V, S.Nonempty →
    (∑ x ∈ S, (G.neighborFinset x ∩ S).card) + 6 * S.card < 2 * ∑ x ∈ S, G.degree x

structure Restrictions : Prop extends Ground G col where
  A : ∀ v a b c d e, 7 ≤ G.degree v → ¬ Rainbow G col [v,a,b,c,d,e]
  B : ∀ v a b c d, 7 ≤ G.degree v → Rainbow G col [v,a,b,c,d] → G.degree d ≤ 5
  C' : ∀ x v a b c d, 7 ≤ G.degree v → Rainbow G col [x,v,a,b,c,d] → G.degree x ≤ 5
  D : ∀ v, 7 ≤ G.degree v → (∀ a b c d, ¬ Rainbow G col [v,a,b,c,d]) →
    ∀ x, G.Adj v x → G.degree x ≤ 5

end Rainbow6.Charge

