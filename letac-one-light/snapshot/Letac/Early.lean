module
public import Letac.One

/-! Early coefficients of the second sequence in the one-light-label case. -/
public section
noncomputable section
namespace Letac.One
open Finset
variable (D : One)

private theorem pair_light_le (n : ℤ) {i k : ℕ} (hi : i ≤ D.p) (hk : k ≤ D.p) (hne : i ≠ k) :
    D.b (n-D.u i) + D.b (n-D.u k) + D.a * D.b (n-D.t) ≤ D.mass n := by
  have hs : ({i,k} : Finset ℕ) ⊆ range (D.p+1) := by
    simp [insert_subset_iff]
    omega
  unfold mass
  apply add_le_add_left
  rw [← sum_pair (f := fun j => D.b (n-D.u j)) hne]
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => D.bn _)

theorem two_le (n : ℤ) {i k : ℕ} (hi : i ≤ D.p) (hk : k ≤ D.p) (hne : i ≠ k) :
    D.b (n-D.u i) + D.b (n-D.u k) ≤ D.mass n :=
  (le_add_of_nonneg_right (mul_nonneg D.ha.le (D.bn _))).trans (D.pair_light_le n hi hk hne)

/-- A full unit contribution forces every other unit contribution to vanish. -/
theorem unit_zero {j : ℤ} (hj : D.b j = 1) {i k : ℕ} (hi : i ≤ D.p) (hk : k ≤ D.p)
    (hne : i ≠ k) : D.b (j + D.u i - D.u k) = 0 := by
  have h := (D.two_le (j+D.u i) hi hk hne).trans (D.mass_le _)
  rw [add_sub_cancel_right, hj] at h
  exact le_antisymm (by linarith) (D.bn _)

/-- If the positive unit labels sample binary coefficients, the remaining
contributions together are also binary. -/
private theorem remainder_binary {n : ℤ}
    (h : ∀ i : ℕ, i ≤ D.p → 0 < i → D.b (n-D.u i) = 0 ∨ D.b (n-D.u i) = 1) :
    D.b n + D.a * D.b (n-D.t) = 0 ∨ D.b n + D.a * D.b (n-D.t) = 1 := by
  by_cases hz : D.b n + D.a * D.b (n-D.t) = 0
  · exact Or.inl hz
  have he : D.mass n = D.b n + D.a * D.b (n-D.t) := by
    unfold mass
    rw [sum_eq_single_of_mem 0 (by simp), D.u0, sub_zero]
    intro i hi hne
    have hip := Nat.le_of_lt_succ (mem_range.mp hi)
    apply (h i hip (Nat.pos_of_ne_zero hne)).resolve_right
    intro hu
    have hle := (D.pair_light_le n hip (Nat.zero_le _) hne).trans (D.mass_le _)
    rw [hu, D.u0, sub_zero] at hle
    exact hz (by linarith [D.bn n, mul_nonneg D.ha.le (D.bn (n-D.t))])
  rw [← he]
  exact D.flat n

theorem binary {j : ℤ} (h : j < D.t) : D.b j = 0 ∨ D.b j = 1 := by
  suffices ∀ N : ℕ, ∀ n : ℤ, n < N → n < D.t → D.b n = 0 ∨ D.b n = 1 from
    this (j.toNat+1) j (by omega) h
  intro N
  induction N with
  | zero =>
    intro n hn _
    exact Or.inl (D.neg n (by omega))
  | succ N ih =>
    intro n hn ht
    have hb := D.remainder_binary (n := n) fun i hi hpos => by
      have hu := D.ub hi hpos
      have hr := D.hr
      exact ih _ (by omega) (by omega)
    simpa [D.neg (n-D.t) (by omega)] using hb

private theorem low {w : ℤ} (hw : w < D.r) :
    D.b (D.t+w) + D.a * D.b w = 0 ∨ D.b (D.t+w) + D.a * D.b w = 1 := by
  have hb := D.remainder_binary (n := D.t+w) fun i hi hpos => by
    have hu := D.ub hi hpos
    exact D.binary (by omega)
  simpa using hb

theorem low_binary {w : ℤ} (hw : w < D.r) (hb : D.b w = 0) :
    D.b (D.t+w) = 0 ∨ D.b (D.t+w) = 1 := by
  simpa [hb] using D.low hw

theorem low_unit {w : ℤ} (hw : w < D.r) (hb : D.b w = 1) :
    D.b (D.t+w) = 1-D.a := by
  have h := D.low hw
  rw [hb, mul_one] at h
  rcases h with h | h <;> linarith [D.bn (D.t+w), D.ha]

end Letac.One
