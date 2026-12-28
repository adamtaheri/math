module
public import Letac.Bridge

/-! Minimal geometry before deriving the smallest-gap condition. -/
@[expose] public section
noncomputable section
namespace Letac
open Finset

structure Weak where
  p : ℕ
  hp : 2 ≤ p
  u : ℕ → ℤ
  t : ℤ
  a : ℝ
  b : ℤ → ℝ
  u0 : u 0 = 0
  inc : ∀ {i k : ℕ}, i < k → k ≤ p → u i < u k
  symm : ∀ i : ℕ, i ≤ p → u (p-i) = u p - u i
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
