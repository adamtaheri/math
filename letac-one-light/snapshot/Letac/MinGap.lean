module
public import Letac.Weak

/-! The first gap is minimal even when the light label precedes the first
positive unit label. The translated matrix is needed only at shift zero. -/
public section
noncomputable section
namespace Letac.Weak
open Finset
variable (D : Weak)

private theorem pair_bound (n : ℤ) {i k : ℕ} (hi : i ≤ D.p) (hk : k ≤ D.p) (hne : i ≠ k) :
    D.b (n-D.u i) + D.b (n-D.u k) + D.a * D.b (n-D.t) ≤ 1 := by
  have hs : ({i,k} : Finset ℕ) ⊆ range (D.p+1) := by
    simp [insert_subset_iff]
    omega
  have h := sum_le_sum_of_subset_of_nonneg (f := fun j => D.b (n-D.u j)) hs
    (fun _ _ _ => D.bn _)
  rw [sum_pair hne] at h
  have he := D.flat n
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with he | he <;> linarith

private theorem difference_zero {i k : ℕ} (hi : i ≤ D.p) (hk : k < i) :
    D.b (D.u i - D.u k) = 0 := by
  have h := D.pair_bound (D.u i) hi (hk.le.trans hi) hk.ne'
  rw [sub_self, D.b0] at h
  exact le_antisymm (by linarith [mul_nonneg D.ha.le (D.bn (D.u i-D.t))]) (D.bn _)

private theorem remainder_binary {n : ℤ}
    (h : ∀ i : ℕ, i ≤ D.p → 0 < i → D.b (n-D.u i) = 0 ∨ D.b (n-D.u i) = 1) :
    D.b n + D.a * D.b (n-D.t) = 0 ∨ D.b n + D.a * D.b (n-D.t) = 1 := by
  by_cases hz : D.b n + D.a * D.b (n-D.t) = 0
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
  exact hz (by linarith [D.bn n, mul_nonneg D.ha.le (D.bn (n-D.t))])

private theorem below_light {j : ℤ} (h : j < D.t) : D.b j = 0 ∨ D.b j = 1 := by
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
      have hu := D.inc hpos hi
      rw [D.u0] at hu
      exact ih _ (by omega) (by omega)
    simpa [D.neg (n-D.t) (by omega)] using hb

private theorem low {w : ℤ} (hw : w < D.u 1) :
    D.b (D.t+w) + D.a * D.b w = 0 ∨ D.b (D.t+w) + D.a * D.b w = 1 := by
  have hb := D.remainder_binary (n := D.t+w) fun i hi hpos => by
    have hu : D.u 1 ≤ D.u i := by
      rcases (show 1 ≤ i from hpos).eq_or_lt with he | hl
      · rw [he]
      · exact (D.inc hl hi).le
    exact D.below_light (by omega)
  simpa using hb

private theorem diagonal : D.b D.t = 1-D.a := by
  have hu := D.inc (show 0 < 1 by decide) (by have := D.hp; omega)
  rw [D.u0] at hu
  have h := D.low hu
  rw [add_zero, D.b0, mul_one] at h
  rcases h with h | h <;> linarith [D.bn D.t, D.ha]

private theorem upper_zero {i k : ℕ} (hik : i < k) (hk : k ≤ D.p) :
    D.b (D.t+D.u i-D.u k) = 0 := by
  have hlt := D.inc hik hk
  apply (D.below_light (j := D.t+D.u i-D.u k) (by omega)).resolve_right
  intro ho
  have hle := D.pair_bound (D.t+D.u i) (hik.le.trans hk) hk hik.ne
  rw [add_sub_cancel_right, D.diagonal, ho] at hle
  linarith [D.small, mul_nonneg D.ha.le (D.bn (D.t+D.u i-D.t))]

/-- After removing its diagonal the translated matrix has row sum a in
every positive row. Reflection then fills the first subdiagonal. -/
private theorem subdiagonal (i : ℕ) (hi : i < D.p) :
    D.b (D.t + D.u (i+1) - D.u i) = D.a := by
  let M (l m : ℕ) := D.b (D.t+D.u l-D.u m) - if m = l then D.b D.t else 0
  have hn : ∀ l ≤ D.p, ∀ m ≤ D.p, 0 ≤ M l m := by
    intro l _ m _
    by_cases he : m = l
    · simp [M, he]
    · simpa [M, he] using D.bn (D.t+D.u l-D.u m)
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
    have hsum : (∑ m ∈ range (D.p+1), D.b (D.t+D.u l-D.u m)) = 1 := by
      have hle := single_le_sum (f := fun m => D.b (D.t+D.u l-D.u m)) (fun _ _ => D.bn _)
        (show l ∈ range (D.p+1) from mem_range.mpr (by omega))
      rw [add_sub_cancel_right, D.diagonal] at hle
      exact Or.resolve_left hflat ((lt_of_lt_of_le (sub_pos.mpr D.small) hle).ne')
    simp only [M, sum_sub_distrib, hsum, sum_ite_eq', mem_range,
      ite_eq_left (Nat.lt_succ_of_le hl), D.diagonal]
    ring
  simpa [M] using triangular hn hu hs hr (i+1) hi i (Nat.lt_succ_self i)

/-- Every gap between successive unit labels is at least the first gap. -/
theorem minimum (i : ℕ) (hi : i < D.p) : D.u i + D.u 1 ≤ D.u (i+1) := by
  by_contra! h
  have hz := D.difference_zero (i := i+1) hi (Nat.lt_succ_self i)
  have hb := D.low (w := D.u (i+1)-D.u i) (by omega)
  rw [← add_sub_assoc, D.subdiagonal i hi, hz, mul_zero, add_zero] at hb
  exact hb.elim D.ha.ne' D.small.ne

end Letac.Weak
