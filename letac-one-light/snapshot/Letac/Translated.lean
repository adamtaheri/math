module
public import Letac.Early
public import Letac.Triangular

/-! The translated matrix of unit contributions for a second-die unit below 2r. -/
public section
noncomputable section
namespace Letac.One
open Finset
variable (D : One)

private theorem upper_binary {j : ℤ} (hj : D.b j = 1) (hlt : j < 2*D.r)
    {i k : ℕ} (hik : i < k) (hk : k ≤ D.p) :
    D.b (D.t+j+D.u i-D.u k) = 0 ∨ D.b (D.t+j+D.u i-D.u k) = 1 := by
  have hsep := D.sep hik hk
  have hz := D.unit_zero hj (hik.le.trans hk) hk hik.ne
  rw [show D.t+j+D.u i-D.u k = D.t+(j+D.u i-D.u k) by omega]
  exact D.low_binary (by omega) hz

/-- The lighter label contributes a to row zero. All off-diagonal entries
in this row are binary, so only the diagonal can contribute the remainder. -/
theorem translated_diag {j : ℤ} (hj : D.b j = 1) (hlt : j < 2*D.r) :
    D.b (D.t+j) = 1-D.a := by
  have hsum : (∑ k ∈ range (D.p+1), D.b (D.t+j-D.u k)) = 1-D.a := by
    have hn : 0 ≤ ∑ k ∈ range (D.p+1), D.b (D.t+j-D.u k) :=
      sum_nonneg (fun _ _ => D.bn _)
    have he : D.mass (D.t+j) = 0 ∨ D.mass (D.t+j) = 1 := D.flat _
    unfold mass at he
    rw [add_sub_cancel_left, hj, mul_one] at he
    rcases he with he | he <;> linarith [D.ha]
  have hz : ∀ k ∈ range (D.p+1), k ≠ 0 → D.b (D.t+j-D.u k) = 0 := by
    intro k hk hne
    have hb := D.upper_binary hj hlt (Nat.pos_of_ne_zero hne)
      (Nat.le_of_lt_succ (mem_range.mp hk))
    rw [D.u0, add_zero] at hb
    apply hb.resolve_right
    intro ho
    have hle := single_le_sum (f := fun i => D.b (D.t+j-D.u i)) (fun _ _ => D.bn _) hk
    rw [hsum, ho] at hle
    linarith [D.ha]
  rw [sum_eq_single_of_mem 0 (by simp) hz, D.u0, sub_zero] at hsum
  exact hsum

/-- The positive diagonal excludes every binary entry above it. -/
theorem translated_upper {j : ℤ} (hj : D.b j = 1) (hlt : j < 2*D.r)
    {i k : ℕ} (hik : i < k) (hk : k ≤ D.p) : D.b (D.t+j+D.u i-D.u k) = 0 := by
  apply (D.upper_binary hj hlt hik hk).resolve_right
  intro ho
  have hle := (D.two_le (D.t+j+D.u i) (hik.le.trans hk) hk hik.ne).trans (D.mass_le _)
  rw [add_sub_cancel_right, D.translated_diag hj hlt, ho] at hle
  linarith [D.small]

/-- Below the diagonal, only consecutive differences contribute. -/
theorem translated {j : ℤ} (hj : D.b j = 1) (hlt : j < 2*D.r) {i k : ℕ}
    (hi : i ≤ D.p) (hk : k < i) :
    D.b (D.t + j + D.u i - D.u k) = if i = k+1 then D.a else 0 := by
  let M (l m : ℕ) := D.b (D.t+j+D.u l-D.u m) - if m = l then D.b (D.t+j) else 0
  have hn : ∀ l ≤ D.p, ∀ m ≤ D.p, 0 ≤ M l m := by
    intro l _ m _
    by_cases he : m = l
    · simp [M, he]
    · simpa [M, he] using D.bn (D.t+j+D.u l-D.u m)
  have hu : ∀ l ≤ D.p, ∀ m ≤ D.p, l ≤ m → M l m = 0 := by
    intro l _ m hm hlm
    rcases hlm.eq_or_lt with he | ht
    · simp [M, he]
    · simp [M, ht.ne', D.translated_upper hj hlt ht hm]
  have hs : ∀ l ≤ D.p, ∀ m ≤ D.p, M l m = M (D.p-m) (D.p-l) := by
    intro l hl m hm
    have he : D.p-l = D.p-m ↔ m = l := by omega
    simp only [M, D.symm m hm, D.symm l hl, he]
    congr 2
    omega
  have hr : ∀ l ≤ D.p, 0 < l → (∑ m ∈ range (D.p+1), M l m) = D.a := by
    intro l hl hpos
    have hdiag := D.translated_diag hj hlt
    have hle := D.term_le (D.t+j+D.u l) hl
    rw [add_sub_cancel_right, hdiag] at hle
    have hsum := D.eq_one (lt_of_lt_of_le (sub_pos.mpr D.small) hle)
    have hz := D.unit_zero hj hl (Nat.zero_le D.p) hpos.ne'
    rw [D.u0, sub_zero] at hz
    unfold mass at hsum
    rw [show D.t+j+D.u l-D.t = j+D.u l by omega, hz, mul_zero, add_zero] at hsum
    simp only [M, sum_sub_distrib, hsum, sum_ite_eq', mem_range,
      ite_eq_left (Nat.lt_succ_of_le hl), hdiag]
    ring
  simpa [M, hk.ne] using triangular hn hu hs hr i hi k hk

end Letac.One
