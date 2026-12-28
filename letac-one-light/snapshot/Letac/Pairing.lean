module
public import Letac.PairSetup

/-!
The first isolated unit would need a contribution from one of the
earlier pairs. Reflection puts this contribution in a row which is full.
-/
public section
noncomputable section
namespace Letac.One
open Finset
variable (D : One)

theorem first_gap_mass : D.b (D.t+D.r) = D.a := by
  have h := D.translated D.b0 (by have := D.hr; omega) D.hp (by decide : 0 < 1)
  simpa [D.u0,D.u1] using h

private theorem three_le (n : ℤ) {i j k : ℕ} (hi : i ≤ D.p) (hj : j ≤ D.p)
    (hk : k ≤ D.p) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    D.b (n-D.u i) + (D.b (n-D.u j) + D.b (n-D.u k)) ≤ 1 := by
  have hs : ({i,j,k} : Finset ℕ) ⊆ range (D.p+1) := by
    simp [insert_subset_iff]; omega
  have h := sum_le_sum_of_subset_of_nonneg (f := fun m => D.b (n-D.u m)) hs
    (fun _ _ _ => D.bn _)
  have hle : (∑ m ∈ range (D.p+1), D.b (n-D.u m)) ≤ D.mass n :=
    le_add_of_nonneg_right (mul_nonneg D.ha.le (D.bn _))
  simpa [hij,hik,hjk] using h.trans (hle.trans (D.mass_le n))

private theorem paired_right (hb : D.b (D.t+2*D.r) = 1-D.a)
    {i k l : ℕ} (hi : i ≤ D.p) (hk : k < i) (hl : l ≤ D.p)
    (he : D.u l = D.u k + D.r) (hne : ¬ D.Matched i) :
    D.b (D.t+D.r+D.u i-D.u k) = 0 := by
  have hr := D.hr
  have hli : l ≠ i := by
    intro h
    exact hne ⟨k,by omega,Or.inr (by rw [← h]; exact he)⟩
  have hlk : l ≠ k := by intro h; rw [h] at he; omega
  let n := D.t+2*D.r+D.u (D.p-l)
  have h := D.three_le n (i := D.p-l) (j := D.p-k) (k := D.p-i)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hs := D.symm l hl
  have hs' := D.symm k (by omega)
  have hs'' := D.symm i hi
  rw [show n-D.u (D.p-l) = D.t+2*D.r by unfold n; omega,
      show n-D.u (D.p-k) = D.t+D.r by unfold n; omega,
      show n-D.u (D.p-i) = D.t+D.r+D.u i-D.u k by unfold n; omega,
      hb, D.first_gap_mass] at h
  exact le_antisymm (by linarith) (D.bn _)

private theorem previous_zero (hb : D.b (D.t+2*D.r) = 1-D.a)
    {i k : ℕ} (hi : i ≤ D.p) (hk : k < i) (hp : D.Matched k) (hne : ¬ D.Matched i) :
    D.b (D.t+D.r+D.u i-D.u k) = 0 := by
  obtain ⟨l,hl,h | h⟩ := hp
  · exact D.paired_right hb hi hk hl h hne
  · have hr := D.hr
    have hlk : l < k := by
      by_contra! hkl
      rcases hkl.eq_or_lt with he | he
      · rw [he] at h; omega
      · have := D.sep he hl
        omega
    have ht := D.translated D.b0 (by omega) hi (lt_trans hlk hk)
    rw [ite_eq_right (by omega), add_zero, show D.t+D.u i-D.u l = D.t+D.r+D.u i-D.u k by omega] at ht
    exact ht

theorem isolated_eq (hb : D.b (D.t+2*D.r) = 1-D.a)
    {i : ℕ} (hi : i ≤ D.p) (hne : ¬ D.Matched i)
    (hp : ∀ k < i, D.Matched k) :
    D.a*(1+D.b (D.r+D.u i)) = 1 := by
  let n := D.t+D.r+D.u i
  have hc : D.b (n-D.u i) = D.a := by
    rw [show n-D.u i = D.t+D.r by unfold n; omega, D.first_gap_mass]
  have hm := D.eq_one ((show 0 < D.b (n-D.u i) by rw [hc]; exact D.ha).trans_le (D.term_le n hi))
  have hz (k : ℕ) (hk : k ∈ range (D.p+1)) (hki : k ≠ i) : D.b (n-D.u k) = 0 := by
    rcases hki.lt_or_gt with h | h
    · exact D.previous_zero hb hi h (hp k h) hne
    · have hk' : k ≤ D.p := by exact Nat.le_of_lt_succ (mem_range.mp hk)
      have hs := D.sep h hk'
      have ht : D.u k ≠ D.u i+D.r := fun e => hne ⟨k,hk',Or.inl e⟩
      apply (D.binary (show n-D.u k < D.t by unfold n; omega)).resolve_right
      intro h1
      have := D.two_le n hi hk' hki.symm
      linarith [D.ha]
  unfold mass at hm
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega)) hz, hc,
    show n-D.t = D.r+D.u i by unfold n; omega] at hm
  linarith

theorem avoid_low {q : ℤ} (hq : q < D.t+D.r) : D.a*(1+D.b q) ≠ 1 := by
  have hn : D.a * 2 ≠ 1 := by simpa using D.no_reciprocal 2 (by decide)
  have he : D.b q = 0 ∨ D.b q = 1 ∨ D.b q = 1-D.a := by
    have hq' : q-D.t < D.r := by omega
    rcases D.binary (hq'.trans D.ht) with hz | hu
    · have hx := D.low_binary hq' hz
      rw [show D.t+(q-D.t) = q by omega] at hx
      exact hx.imp_right Or.inl
    · have hx := D.low_unit hq' hu
      rw [show D.t+(q-D.t) = q by omega] at hx
      exact Or.inr (Or.inr hx)
  rcases he with h | h | h
  · simpa [h] using D.small.ne
  · rw [h]; norm_num; exact hn
  · rw [h]
    have := mul_pos (sub_pos.mpr D.small) (sub_pos.mpr D.small)
    intro h'
    nlinarith

theorem reflect_match {i : ℕ} (hi : i ≤ D.p) (h : D.Matched (D.p-i)) : D.Matched i := by
  obtain ⟨k,hk,he⟩ := h
  have := D.symm i hi
  have := D.symm k hk
  exact ⟨D.p-k,by omega,by omega⟩

theorem pair_if (hb : D.b (D.t+2*D.r) = 1-D.a)
    (hor : D.u D.p ≤ 2*D.t ∨ D.a < 1/2) : D.Pairs := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_contra hne
    have h := D.isolated_eq hb hi hne (fun k hk => ih k hk (by omega))
    rcases hor with hor | hor
    · have hi' : i ≤ D.p-i := by
        by_contra! hp
        exact hne (D.reflect_match hi (ih _ hp (by omega)))
      have hu : D.u i ≤ D.u (D.p-i) := by
        rcases hi'.eq_or_lt with he | he
        · exact le_of_eq (congrArg D.u he)
        · have := D.sep he (by omega)
          have := D.hr
          omega
      have ho := D.symm i hi
      have ht : D.u i ≠ D.t := D.off i hi
      exact D.avoid_low (by omega : D.r+D.u i < D.t+D.r) h
    · nlinarith [mul_le_of_le_one_right D.ha.le (D.bound (D.r+D.u i))]

end Letac.One
