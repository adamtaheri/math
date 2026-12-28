module
public import Letac.Stage

/-! The first gap is minimal even when the light label precedes the first
positive unit label. The translated matrix is needed only at shift zero. -/
public section
noncomputable section
namespace Letac.Stage
open Finset
variable (D : Stage)

private theorem pair_bound (n : ℤ) {i k : ℕ} (hi : i ≤ D.p) (hk : k ≤ D.p) (hne : i ≠ k) :
    D.v (n-D.u i) + D.v (n-D.u k) + D.a * D.b (n-D.t) ≤ 1 := by
  have hs : ({i,k} : Finset ℕ) ⊆ range (D.p+1) := by
    simp [insert_subset_iff]
    omega
  have h := sum_le_sum_of_subset_of_nonneg (f := fun j => D.v (n-D.u j)) hs
    (fun _ _ _ => D.vn _)
  rw [sum_pair hne] at h
  have he := D.flat n
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with he | he <;> linarith

theorem difference_zero {i k : ℕ} (hi : i ≤ D.p) (hk : k < i) :
    D.b (D.u i - D.u k) = 0 := by
  have h := D.pair_bound (D.u i) hi (hk.le.trans hi) hk.ne'
  rw [sub_self, D.v0] at h
  exact le_antisymm ((D.le _).trans (by linarith [mul_nonneg D.ha.le (D.bn (D.u i-D.t))])) (D.bn _)

private theorem remainder_binary {n : ℤ}
    (h : ∀ i : ℕ, i ≤ D.p → 0 < i → D.v (n-D.u i) = 0 ∨ D.v (n-D.u i) = 1) :
    D.v n + D.a * D.b (n-D.t) = 0 ∨ D.v n + D.a * D.b (n-D.t) = 1 := by
  by_cases hz : D.v n + D.a * D.b (n-D.t) = 0
  · exact Or.inl hz
  have he := D.flat n
  rw [sum_eq_single_of_mem 0 (by simp), D.u0, sub_zero] at he
  · exact he
  intro i hi hne
  have hip := Nat.le_of_lt_succ (mem_range.mp hi)
  apply (h i hip (Nat.pos_of_ne_zero hne)).resolve_right
  intro hu
  have hle := D.pair_bound n hip (Nat.zero_le _) hne
  rw [hu, D.u0, sub_zero] at hle
  exact hz (by linarith [D.vn n, mul_nonneg D.ha.le (D.bn (n-D.t))])

private theorem low {w : ℤ} (hw : w < D.u 1) :
    D.v (D.t+w) + D.a * D.b w = 0 ∨ D.v (D.t+w) + D.a * D.b w = 1 := by
  have hb := D.remainder_binary (n := D.t+w) fun i hi hpos => by
    have hu : D.u 1 ≤ D.u i := by
      rcases (show 1 ≤ i from hpos).eq_or_lt with he | hl
      · rw [he]
      · exact (D.inc hl hi).le
    exact D.vbinary (by omega)
  simpa using hb

private theorem diagonal : D.v D.t = 1-D.a := by
  have hu := D.inc (show 0 < 1 by decide) (by have := D.hp; omega)
  rw [D.u0] at hu
  have h := D.low hu
  rw [add_zero, D.b0, mul_one] at h
  rcases h with h | h <;> linarith [D.vn D.t, D.ha]

private theorem upper_zero {i k : ℕ} (hik : i < k) (hk : k ≤ D.p) :
    D.v (D.t+D.u i-D.u k) = 0 := by
  have hlt := D.inc hik hk
  apply (D.vbinary (j := D.t+D.u i-D.u k) (by omega)).resolve_right
  intro ho
  have hle := D.pair_bound (D.t+D.u i) (hik.le.trans hk) hk hik.ne
  rw [add_sub_cancel_right, D.diagonal, ho] at hle
  linarith [D.small, mul_nonneg D.ha.le (D.bn (D.t+D.u i-D.t))]

/-- After removing its diagonal the translated matrix has row sum a in
every positive row. Reflection then fills the first subdiagonal. -/
theorem translated0 {i k : ℕ} (hi : i ≤ D.p) (hk : k < i) :
    D.v (D.t + D.u i - D.u k) = if i = k+1 then D.a else 0 := by
  let M (l m : ℕ) := D.v (D.t+D.u l-D.u m) - if m = l then D.v D.t else 0
  have hn : ∀ l ≤ D.p, ∀ m ≤ D.p, 0 ≤ M l m := by
    intro l _ m _
    by_cases he : m = l
    · simp [M, he]
    · simpa [M, he] using D.vn (D.t+D.u l-D.u m)
  have hu : ∀ l ≤ D.p, ∀ m ≤ D.p, l ≤ m → M l m = 0 := by
    intro l _ m hm hlm
    rcases hlm.eq_or_lt with he | ht
    · simp [M, he]
    · simp [M, ht.ne', D.upper_zero ht hm]
  have hs : ∀ l ≤ D.p, ∀ m ≤ D.p, M l m = M (D.p-m) (D.p-l) := by
    intro l hl m hm
    have he : D.p-l = D.p-m ↔ m = l := by omega
    simp only [M, D.symm m hm, D.symm l hl, he]
    congr 2
    omega
  have hr : ∀ l ≤ D.p, 0 < l → (∑ m ∈ range (D.p+1), M l m) = D.a := by
    intro l hl hpos
    have hz := D.difference_zero hl hpos
    rw [D.u0, sub_zero] at hz
    have hflat := D.flat (D.t+D.u l)
    rw [add_sub_cancel_left, hz, mul_zero, add_zero] at hflat
    have hsum : (∑ m ∈ range (D.p+1), D.v (D.t+D.u l-D.u m)) = 1 := by
      have hle := single_le_sum (f := fun m => D.v (D.t+D.u l-D.u m)) (fun _ _ => D.vn _)
        (show l ∈ range (D.p+1) from mem_range.mpr (by omega))
      rw [add_sub_cancel_right, D.diagonal] at hle
      exact Or.resolve_left hflat ((lt_of_lt_of_le (sub_pos.mpr D.small) hle).ne')
    simp only [M, sum_sub_distrib, hsum, sum_ite_eq', mem_range,
      ite_eq_left (Nat.lt_succ_of_le hl), D.diagonal]
    ring
  simpa [M,hk.ne] using triangular hn hu hs hr i hi k hk

theorem subdiagonal (i : ℕ) (hi : i < D.p) :
    D.v (D.t + D.u (i+1) - D.u i) = D.a := by
  simpa using D.translated0 hi (Nat.lt_succ_self i)

/-- Every gap between successive unit labels is at least the first gap. -/
theorem step (i : ℕ) (hi : i < D.p) : D.u i + D.r ≤ D.u (i+1) := by
  unfold r
  by_contra! h
  have hz := D.difference_zero (i := i+1) hi (Nat.lt_succ_self i)
  have hb := D.low (w := D.u (i+1)-D.u i) (by omega)
  rw [← add_sub_assoc, D.subdiagonal i hi, hz, mul_zero, add_zero] at hb
  exact hb.elim D.ha.ne' D.small.ne


theorem sep {i k : ℕ} (hik : i < k) (hk : k ≤ D.p) : D.u i + D.r ≤ D.u k := by
  have h := D.step i (by omega)
  rcases eq_or_lt_of_le (show i+1 ≤ k by omega) with he|he
  · rwa [← he]
  · exact h.trans (D.inc he hk).le

theorem eq_one {n : ℤ} (h : 0 < D.mass n) : D.mass n = 1 := by
  have he : D.mass n = 0 ∨ D.mass n = 1 := D.flat n
  exact he.resolve_left h.ne'

theorem term_le (n : ℤ) {i : ℕ} (hi : i ≤ D.p) : D.v (n-D.u i) ≤ D.mass n := by
  have hle := single_le_sum (f := fun k => D.v (n-D.u k)) (fun _ _ => D.vn _)
    (show i ∈ range (D.p+1) from mem_range.mpr (by omega))
  exact hle.trans (le_add_of_nonneg_right (mul_nonneg D.ha.le (D.bn _)))

theorem two_le (n : ℤ) {i k : ℕ} (hi : i ≤ D.p) (hk : k ≤ D.p) (hne : i ≠ k) :
    D.v (n-D.u i) + D.v (n-D.u k) ≤ D.mass n := by
  have hs : ({i,k} : Finset ℕ) ⊆ range (D.p+1) := by
    simp [insert_subset_iff]
    omega
  unfold mass
  rw [← sum_pair (f := fun j => D.v (n-D.u j)) hne]
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => D.vn _)).trans
    (le_add_of_nonneg_right (mul_nonneg D.ha.le (D.bn _)))

theorem unit_zero {j : ℤ} (hj : D.b j = 1) {i k : ℕ} (hi : i ≤ D.p) (hk : k ≤ D.p)
    (hne : i ≠ k) : D.b (j+D.u i-D.u k) = 0 := by
  have h := (D.two_le (j+D.u i) hi hk hne).trans (D.mass_le _)
  rw [add_sub_cancel_right] at h
  exact le_antisymm ((D.le _).trans (by linarith [D.le j])) (D.bn _)

theorem low_binary {w : ℤ} (hw : w < D.r) (hb : D.b w = 0) :
    D.v (D.t+w) = 0 ∨ D.v (D.t+w) = 1 := by
  simpa [hb] using D.low hw

end Letac.Stage
