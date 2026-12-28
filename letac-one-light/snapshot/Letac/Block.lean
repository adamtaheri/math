module
public import Letac.Main
/-! Sum of a sequence over a digit in the indicator factorization. -/
@[expose] public section
noncomputable section
namespace Letac
open Finset

def block (r : ℤ) (L : ℕ) (w : ℤ → ℝ) (n : ℤ) :=
  ∑ k ∈ range L, w (n - (k:ℤ)*r)

end Letac
