import Frontier.Model

/-! # The observed law and its mean ceiling -/
noncomputable section
namespace «GL»
variable {I : Type} [Fintype I] [DecidableEq I]

def Witness {J : Type} [Fintype J] (L : Law I J) (ε : ℝ) : Prop :=
  2 ≤ Fintype.card J ∧ (Fintype.card J : ℝ) * (1 - L.b) < min ε 1 ∧ L.Admissible

end «GL»
