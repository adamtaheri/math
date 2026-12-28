module
public import Letac.Gaps

/-! A neighbor at the first spacing. -/
@[expose] public section
noncomputable section
namespace Letac.One
def Matched (D : One) (i : ℕ) : Prop :=
  ∃ k ≤ D.p, D.u k = D.u i + D.r ∨ D.u i = D.u k + D.r

def Pairs (D : One) : Prop := ∀ i ≤ D.p, D.Matched i

end Letac.One
