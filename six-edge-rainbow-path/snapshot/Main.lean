import Sound
import SpeedChecked

/-!
# The rainbow Turán bound for six edges

The four seed exclusions are proved by kernel reduction and ordinary
structural inductions. The proof uses no assumptions on the palette.
-/
namespace Rainbow6
open Charge Charge.Cert
universe u w
variable {V : Type u} {C : Type w} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {col : V → V → C}

/-- Turn the four kernel-checked exclusion trees into the hypotheses
used by the counting argument. -/
theorem localStep [DecidableEq C] : LocalStep.{u,w} C := by
  intro W _ _ J _ f h
  exact restrictions_of_seeds h (Speed.unseenA h) (Speed.unseenB h)
    (Speed.unseenC h) (Speed.unseenD h)

theorem upper (h : PathFree G col) : G.edgeFinset.card ≤ 3 * Fintype.card V := by
  classical
  exact reduction localStep counting h

/-- A proper symmetric coloring of the edges of a finite simple graph
with strictly more than three times as many edges as vertices forces
seven pairwise distinct vertices joined by six pairwise different colors. -/
theorem six_edges
    (proper : ∀ v x y, G.Adj v x → G.Adj v y → col v x = col v y → x = y)
    (symm : ∀ v x, G.Adj v x → col v x = col x v)
    (hex : 3 * Fintype.card V < G.edgeFinset.card) :
    ∃ v a b c d e f, Rainbow G col [v,a,b,c,d,e,f] := by
  classical
  exact force_six localStep counting proper symm hex

#print axioms localStep
#print axioms upper
#print axioms six_edges
end Rainbow6
