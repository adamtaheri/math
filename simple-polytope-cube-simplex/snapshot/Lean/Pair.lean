import Base
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Kalai

/-- Two similarly ordered pairs have nonnegative covariance. -/
private theorem pair_order {a b p q : ℕ} (hab : a ≤ b) (hpq : p ≤ q) :
    (a + b) * (p + q) ≤ 2 * (a * p + b * q) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hpq
  nlinarith [Nat.zero_le (k * l)]

private theorem pair_step (a b j : ℕ) :
    (a + b - 2*j) * (a.choose j + b.choose j) ≤
      2 * (j+1) * (a.choose (j+1) + b.choose (j+1)) := by
  have hm : a + b - 2*j ≤ (a-j) + (b-j) := by omega
  apply le_trans (Nat.mul_le_mul_right _ hm)
  rw [Nat.mul_assoc 2, Nat.mul_add (j+1), Nat.mul_comm (j+1),
      Nat.choose_succ_right_eq, Nat.mul_comm (j+1), Nat.choose_succ_right_eq,
      Nat.mul_comm (a.choose j), Nat.mul_comm (b.choose j)]
  rcases le_total a b with h | h
  · exact pair_order (Nat.sub_le_sub_right h j) (Nat.choose_le_choose j h)
  · rw [Nat.add_comm (a-j), Nat.add_comm (a.choose j), Nat.add_comm ((a-j) * _)]
    exact pair_order (Nat.sub_le_sub_right h j) (Nat.choose_le_choose j h)

/-- Count faces of two consecutive dimensions by both sources and sinks. -/
theorem pairCount (V : Finset ℕ) (x : ℕ → ℕ) (d j f g : ℕ)
    (hx : ∀ v ∈ V, x v ≤ d)
    (hp : ∑ v ∈ V, (x v).choose j = f)
    (hm : ∑ v ∈ V, (d - x v).choose j = f)
    (hp' : ∑ v ∈ V, (x v).choose (j+1) = g)
    (hm' : ∑ v ∈ V, (d - x v).choose (j+1) = g) :
    (d - 2*j) * f ≤ 2 * (j+1) * g := by
  have hpoint (v : ℕ) (hv : v ∈ V) :
      (d - 2*j) * ((x v).choose j + (d - x v).choose j) ≤
        2 * (j+1) * ((x v).choose (j+1) + (d - x v).choose (j+1)) := by
    have h := pair_step (x v) (d - x v) j
    rw [Nat.add_sub_of_le (hx v hv)] at h
    exact h
  have hs := Finset.sum_le_sum hpoint
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hp, hm, hp', hm'] at hs
  nlinarith

end Kalai
