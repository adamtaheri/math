import Reduction
import Pair
import Blocking
import Seeds
import Prover

/-!
End-to-end soundness, parameterized only by four finite Boolean checks.
This file is independent of the evaluator used for those checks.
-/
namespace Rainbow6.Charge
open Cert
universe u w

theorem counting {C : Type w} [DecidableEq C] : CountingStep.{u,w} C := by
  intro W _ _ J _ f h
  exact edge_bound (local_of_restrictions J f h (pair_bound J f h))

theorem from_certificates {C : Type w} [DecidableEq C] {a b c d : String}
    (ha : verify ⟨6,0⟩ path5 a = true)
    (hb : verify ⟨5,4⟩ path4 b = true)
    (hc : verify ⟨5,5⟩ pathC c = true)
    (hd : verify ⟨4,1⟩ spoke d = true) : LocalStep.{u,w} C := by
  intro W _ _ J _ f h
  exact restrictions_of_seeds h (verify_sound h ha) (verify_sound h hb)
    (verify_sound h hc) (verify_sound h hd)

/-- Certificate soundness for arbitrary finite simple graphs and arbitrary palettes. -/
theorem bound_of_certificates {a b c d : String}
    (ha : verify ⟨6,0⟩ path5 a = true)
    (hb : verify ⟨5,4⟩ path4 b = true)
    (hc : verify ⟨5,5⟩ pathC c = true)
    (hd : verify ⟨4,1⟩ spoke d = true)
    {V : Type u} {C : Type w} [Fintype V] [DecidableEq V] [DecidableEq C]
    {G : SimpleGraph V} [DecidableRel G.Adj] {col : V → V → C}
    (h : PathFree G col) : G.edgeFinset.card ≤ 3 * Fintype.card V :=
  reduction (from_certificates ha hb hc hd) counting h

#print axioms bound_of_certificates
end Rainbow6.Charge

