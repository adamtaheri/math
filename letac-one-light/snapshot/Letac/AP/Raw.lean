module
public import Letac.Bridge

/-! One lighter label with at least two maxima, before symmetry is derived. -/
@[expose] public section
noncomputable section
namespace Letac
open Finset

structure Raw where
  p : ℕ
  hp : 1 ≤ p
  u : ℕ → ℤ
  t : ℤ
  a : ℝ
  b : ℤ → ℝ
  u0 : u 0 = 0
  inc : ∀ {i k : ℕ}, i < k → k ≤ p → u i < u k
  ht : 0 < t
  lt_end : t < u p
  off : ∀ i : ℕ, i ≤ p → u i ≠ t
  ha : 0 < a
  small : a < 1
  b0 : b 0 = 1
  bn : ∀ j : ℤ, 0 ≤ b j
  bound : ∀ j : ℤ, b j ≤ 1
  neg : ∀ j : ℤ, j < 0 → b j = 0
  finite : ∃ n : ℤ, ∀ j : ℤ, n < j → b j = 0
  flat : ∀ n : ℤ, (∑ i ∈ range (p+1), b (n-u i)) + a*b (n-t) ∈ ({0,1} : Set ℝ)

end Letac
