module
public import Letac.Orient

/-! Compression puts the shorter-scale factors into v. The light term
continues to use b. No symmetry or ordering of the second die is needed. -/
@[expose] public section
noncomputable section
namespace Letac
open Finset
structure Stage where
  p : ℕ
  hp : 1 ≤ p
  u : ℕ → ℤ
  t : ℤ
  a : ℝ
  b : ℤ → ℝ
  v : ℤ → ℝ
  u0 : u 0 = 0
  inc : ∀ {i k : ℕ}, i < k → k ≤ p → u i < u k
  symm : ∀ i : ℕ, i ≤ p → u (p-i) = u p - u i
  ht : 0 < t
  orient : u p ≤ 2*t
  off : ∀ i : ℕ, i ≤ p → u i ≠ t
  ha : 0 < a
  small : a < 1
  b0 : b 0 = 1
  v0 : v 0 = 1
  bn : ∀ j : ℤ, 0 ≤ b j
  le : ∀ j : ℤ, b j ≤ v j
  bound : ∀ j : ℤ, v j ≤ 1
  neg : ∀ j : ℤ, j < 0 → v j = 0
  binary : ∀ {j : ℤ}, j < t → b j = 0 ∨ b j = 1
  vbinary : ∀ {j : ℤ}, j < t → v j = 0 ∨ v j = 1
  avoid : ∀ {j : ℤ}, j < 2*t → a*(1+b j) ≠ 1
  no_reciprocal : ∀ n : ℕ, 1 < n → a*(n:ℝ) ≠ 1
  flat : ∀ n : ℤ, (∑ i ∈ range (p+1), v (n-u i)) + a*b (n-t) ∈ ({0,1} : Set ℝ)

namespace Stage
variable (D : Stage)
def r := D.u 1
theorem u1 : D.u 1 = D.r := rfl
theorem hr : 0 < D.r := by simpa [r,D.u0] using D.inc (by decide : 0 < 1) D.hp
theorem vn (j : ℤ) : 0 ≤ D.v j := (D.bn j).trans (D.le j)
def mass (n : ℤ) := (∑ i ∈ range (D.p+1), D.v (n-D.u i)) + D.a*D.b (n-D.t)
theorem mass_le (n : ℤ) : D.mass n ≤ 1 := by
  have h : D.mass n = 0 ∨ D.mass n = 1 := D.flat _
  rcases h with h|h
  · rw [h]; norm_num
  · exact h.le
end Stage

/-- Recursive mixed-radix description. Each next digit starts strictly
after the next place that would have continued the previous run. -/
inductive Layers : (ℕ → ℤ) → ℕ → Prop where
  | last {u : ℕ → ℤ} {p : ℕ} (hp : 1 ≤ p) (h0 : u 0 = 0) (hr : 0 < u 1)
      (step : ∀ i < p, u (i+1) = u i + u 1) : Layers u p
  | split {u : ℕ → ℤ} {p L q : ℕ} (hl : 2 ≤ L) (hq : 1 ≤ q)
      (size : p+1 = (q+1)*L) (hr : 0 < u 1)
      (runs : ∀ j ≤ q, ∀ k < L, u (j*L+k) = u (j*L) + (k:ℤ)*u 1)
      (gap : ∀ j < q, u (j*L) + (L:ℤ)*u 1 < u ((j+1)*L))
      (tail : Layers (fun j => u (j*L)) q) : Layers u p
end Letac
