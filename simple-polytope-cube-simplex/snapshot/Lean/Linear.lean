import Base
import Mathlib.Data.Nat.Choose.Basic

namespace Kalai

/-- Compare the moment and face recurrences directly. The correction at level
`j` is quadratic in `j`. The unused term is positive in the final step whenever
the preceding moment is positive. -/
theorem ratio (d k L : ℕ) (M f : ℕ → ℕ) (hk : 3 ≤ k) (hL : 2 ≤ L)
    (hd : L * k.choose 2 < d) (h0 : M 0 = f 0) (hpos : 0 < f k)
    (step : ∀ j < k, (j+1) * M (j+1) ≤ (d - 2*j + L*j) * M j)
    (faceStep : ∀ j < k, (d - 2*j) * f j ≤ 2 * (j+1) * f (j+1)) :
    (d - L * k.choose 2) * M k < d * 2^k * f k := by
  let A := fun j : ℕ => d - L * j.choose 2
  let E := fun j : ℕ => L * j.choose 2 * (L*j)
  have cmp (j : ℕ) (hj : j < k) :
      A (j+1) * (d - 2*j + L*j) + E j ≤ A j * (d - 2*j) := by
    have hq : L * (j+1).choose 2 = L*j + L*j.choose 2 := by
      rw [Nat.choose_succ_succ' j 1, Nat.choose_one_right, Nat.mul_add]
    have hb : L * (j+1).choose 2 < d :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left L (Nat.choose_le_choose 2 hj)) hd
    have hA : A (j+1) + L*j = A j := by unfold A; omega
    have hle : A (j+1) + L*j.choose 2 ≤ d - 2*j := by
      have := Nat.mul_le_mul_right j hL
      unfold A
      omega
    calc
      _ = A (j+1) * (d - 2*j) + (A (j+1) + L*j.choose 2) * (L*j) := by
        unfold E
        ring
      _ ≤ A (j+1) * (d - 2*j) + (d - 2*j) * (L*j) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _
      _ = A j * (d - 2*j) := by rw [← hA]; ring
  have advance (j : ℕ) (hj : j < k) (ih : A j * M j ≤ d * 2^j * f j) :
      (j+1) * (A (j+1) * M (j+1)) + E j * M j ≤ (j+1) * (d * 2^(j+1) * f (j+1)) := by
    calc
      _ = A (j+1) * ((j+1) * M (j+1)) + E j * M j := by ring
      _ ≤ A (j+1) * ((d - 2*j + L*j) * M j) + E j * M j :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (step j hj)) _
      _ = (A (j+1) * (d - 2*j + L*j) + E j) * M j := by ring
      _ ≤ A j * (d - 2*j) * M j := Nat.mul_le_mul_right _ (cmp j hj)
      _ = (A j * M j) * (d - 2*j) := by ring
      _ ≤ (d * 2^j * f j) * (d - 2*j) := Nat.mul_le_mul_right _ ih
      _ = d * 2^j * ((d - 2*j) * f j) := by ring
      _ ≤ d * 2^j * (2 * (j+1) * f (j+1)) := Nat.mul_le_mul_left _ (faceStep j hj)
      _ = (j+1) * (d * 2^(j+1) * f (j+1)) := by rw [pow_succ]; ring
  have inv : ∀ j ≤ k, A j * M j ≤ d * 2^j * f j := by
    intro j hj
    induction j with
    | zero => simp [A, h0]
    | succ j ih =>
      have ha := advance j hj (ih (by omega))
      exact Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_right _ _) ha) (Nat.succ_pos j)
  let j := k - 1
  have hj : j < k := by unfold j; omega
  have hj2 : 2 ≤ j := by unfold j; omega
  have heq : j + 1 = k := by unfold j; omega
  by_cases hm : M j = 0
  · have hs := step j hj
    rw [hm, Nat.mul_zero, heq] at hs
    have hmk : M k = 0 := by
      by_contra hn
      exact Nat.not_le_of_gt (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hn)) hs
    rw [hmk, Nat.mul_zero]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by decide))) hpos
  · have hp : 0 < E j * M j :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.choose_pos hj2))
        (Nat.mul_pos (by omega) (by omega))) (Nat.pos_of_ne_zero hm)
    have ha := advance j hj (inv j hj.le)
    rw [heq] at ha
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le (Nat.lt_add_of_pos_right hp) ha)

end Kalai
