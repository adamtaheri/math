module
public import Letac.Early

/-! Propagation of unit coefficients by positive deviations of consecutive gaps. -/
public section
noncomputable section
namespace Letac.One
open Finset
variable (D : One)

private theorem vanish_binary {n : ℤ} (hn : 0 < D.b n) {i : ℕ} (hi : i ≤ D.p) (hp : 0 < i)
    (hb : D.b (n-D.u i) = 0 ∨ D.b (n-D.u i) = 1) : D.b (n-D.u i) = 0 := by
  have h := (D.two_le n (Nat.zero_le _) hi hp.ne).trans (D.mass_le n)
  rw [D.u0, sub_zero] at h
  exact hb.resolve_right (by linarith)

variable (htrans : ∀ {j : ℤ}, D.b j = 1 → j < 2*D.r → ∀ {i k : ℕ}, i ≤ D.p → k < i →
  D.b (D.t+j+D.u i-D.u k) = if i = k+1 then D.a else 0)
include htrans

/-- When the contribution from unit zero is positive, no unit beyond
the first gap can contribute in this range. -/
private theorem first_two {w : ℤ} (hw : w < 3*D.r) (hp : 0 < D.b (D.t+w)) :
    D.b (D.t+w) + D.b (D.t+w-D.r) + D.a * D.b w = 1 := by
  have hle := D.term_le (D.t+w) (Nat.zero_le _)
  rw [D.u0, sub_zero] at hle
  have hm := D.eq_one (hp.trans_le hle)
  have hs : ({0,1} : Finset ℕ) ⊆ range (D.p+1) := by
    simp [insert_subset_iff]
    have := D.hp
    omega
  have hz (i : ℕ) (hi : i ∈ range (D.p+1)) (hne : i ∉ ({0,1} : Finset ℕ)) :
      D.b (D.t+w-D.u i) = 0 := by
    have hip := Nat.le_of_lt_succ (mem_range.mp hi)
    have hgt : 1 < i := by
      simp at hne
      omega
    have hu := D.sep hgt hip
    rw [D.u1] at hu
    have hlow : w-D.u i < D.r := by omega
    have hb : D.b (w-D.u i) = 0 := by
      apply (D.binary (hlow.trans D.ht)).resolve_right
      intro h1
      have hr := D.hr
      have h0 := htrans h1 (by omega) hip (show 0 < i by omega)
      rw [D.u0, sub_zero, show D.t+(w-D.u i)+D.u i = D.t+w by omega,
        ite_eq_right (by omega)] at h0
      exact hp.ne' h0
    apply D.vanish_binary hp hip (by omega)
    rw [add_sub_assoc]
    exact D.low_binary hlow hb
  unfold mass at hm
  rw [← sum_subset hs hz, sum_pair (by decide), D.u0, D.u1, sub_zero,
    add_sub_cancel_left] at hm
  exact hm

/-- The propagation step needs only two exclusions at the single index r+j+x. -/
theorem propagate_local {j x : ℤ} (hj : D.b j = 1) (hx : 0 < x) (hlt : j+x < 2*D.r)
    {k : ℕ} (hk : k < D.p) (he : D.u (k+1) - D.u k = D.r+x)
    (h1 : D.a * (1 + D.b (D.r+(j+x))) ≠ 1)
    (h2 : D.a * (2 + D.b (D.r+(j+x))) ≠ 1) :
    D.b (j+x) = 1 := by
  let d := j+x
  have hd : d < 2*D.r := hlt
  have ha : D.b (D.t+(D.r+d)) = D.a := by
    have ht := htrans hj (by omega) (Nat.succ_le_of_lt hk) (Nat.lt_succ_self k)
    rw [ite_eq_left rfl, show D.t+j+D.u (k+1)-D.u k = D.t+(D.r+d) by dsimp [d]; omega] at ht
    exact ht
  have hu := D.first_two htrans (w := D.r+d) (by omega) (ha.symm ▸ D.ha)
  rw [ha, show D.t+(D.r+d)-D.r = D.t+d by omega] at hu
  have hp : 0 < D.b (D.t+d) := by
    apply lt_of_le_of_ne (D.bn _)
    intro heq
    apply h1
    change D.a * (1 + D.b (D.r+d)) = 1
    linarith only [hu, heq]
  have hr := D.hr
  have hl : d-D.r < D.r := by omega
  have hz : D.b (d-D.r) = 0 := by
    apply (D.binary (hl.trans D.ht)).resolve_right
    intro hb
    have ht := htrans hb (by omega) D.hp (show 0 < 1 by decide)
    rw [ite_eq_left rfl, D.u0, sub_zero, D.u1, show D.t+(d-D.r)+D.r = D.t+d by omega] at ht
    apply h2
    change D.a * (2 + D.b (D.r+d)) = 1
    linarith only [hu, ht]
  have hv := D.first_two htrans (w := d) (by omega) hp
  have hb := D.low_binary hl hz
  rw [← add_sub_assoc, ← D.u1] at hb
  have hv0 := D.vanish_binary hp D.hp (by decide) hb
  rw [D.u1] at hv0
  apply le_antisymm (D.bound _)
  apply le_of_mul_le_mul_left _ D.ha
  linarith only [hu, hv, hv0, mul_nonneg D.ha.le (D.bn (D.r+d))]

theorem propagate (havoid : ∀ {j : ℤ}, j < 3*D.t → ∀ c : ℤ, D.a * ((c:ℝ) + D.b j) ≠ 1)
    {j x : ℤ} (hj : D.b j = 1) (hx : 0 < x) (hlt : j+x < 2*D.r)
    {k : ℕ} (hk : k < D.p) (he : D.u (k+1) - D.u k = D.r+x) : D.b (j+x) = 1 := by
  have hlt' : D.r+(j+x) < 3*D.t := by have := D.ht; omega
  apply D.propagate_local htrans hj hx hlt hk he
  · simpa using havoid hlt' 1
  · simpa using havoid hlt' 2

end Letac.One
