import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Kalai

/-- Repeated labels double the contribution of this vertex. -/
def wt (lab : ℕ → ℕ) (s : Finset ℕ) : ℕ := 2 ^ (s.card - (s.image lab).card)

end Kalai
