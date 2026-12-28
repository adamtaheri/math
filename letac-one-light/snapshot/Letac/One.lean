module
public import Letac.Basic
/-! A direct coefficient formulation for the one-light-label branch. -/
@[expose] public section
noncomputable section
namespace Letac
open Finset

/-- A finite second sequence, with the first factor supported on unit labels
u₀,…,uₚ of weight one and an additional label t of weight a. -/
structure One where
  p : ℕ
  hp : 1 ≤ p
  u : ℕ → ℤ
  r : ℤ
  t : ℤ
  a : ℝ
  b : ℤ → ℝ
  u0 : u 0 = 0
  u1 : u 1 = r
  hr : 0 < r
  step : ∀ i : ℕ, i < p → u i + r ≤ u (i+1)
  symm : ∀ i : ℕ, i ≤ p → u (p-i) = u p - u i
  ht : r < t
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

namespace One
variable (D : One)

theorem sep {i k : ℕ} (hik : i < k) (hk : k ≤ D.p) : D.u i + D.r ≤ D.u k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hs := D.step k hk
    by_cases he : i = k
    · rw [he]; exact hs
    · have := ih (by omega) (by omega)
      have := D.hr
      omega

theorem ub {k : ℕ} (hk : k ≤ D.p) (h : 0 < k) : D.r ≤ D.u k := by
  simpa [D.u0] using D.sep h hk

def mass (n : ℤ) := (∑ i ∈ range (D.p+1), D.b (n-D.u i)) + D.a*D.b (n-D.t)

theorem eq_one {n : ℤ} (h : 0 < D.mass n) : D.mass n = 1 := by
  have he : D.mass n = 0 ∨ D.mass n = 1 := D.flat n
  exact he.resolve_left h.ne'

theorem mass_le (n : ℤ) : D.mass n ≤ 1 := by
  have he : D.mass n = 0 ∨ D.mass n = 1 := D.flat n
  rcases he with h | h
  · rw [h]; norm_num
  · exact h.le

theorem term_le (n : ℤ) {i : ℕ} (hi : i ≤ D.p) : D.b (n-D.u i) ≤ D.mass n := by
  have hle := single_le_sum (f := fun k => D.b (n-D.u k)) (fun _ _ => D.bn _)
    (show i ∈ range (D.p+1) from mem_range.mpr (by omega))
  exact hle.trans (le_add_of_nonneg_right (mul_nonneg D.ha.le (D.bn _)))

end One
end Letac
