import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr

/-! # Products over the children of an ordered family -/
noncomputable section
namespace GL
open Finset Fintype

variable {I : Type}

def monomial {J : Type} [Fintype J] (x : I → ℝ) (w : J → I) := ∏ j, x (w j)

end GL
