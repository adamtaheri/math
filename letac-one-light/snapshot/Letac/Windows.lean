module
public import Letac.Gaps

/-!
Compare any block of successive gaps with the prefix of the same length.
The one-gap propagation in DingTom23's Letac-Gap/General/GapSemigroup.md
is the starting point. For a block, a different translation of the matrix
from twinheterodox's Lemma 6 gives the contribution of each earlier unit.
-/
@[expose] public section
noncomputable section
namespace Letac.One
open Finset

variable (D : One)

/-- Start at x, add the lengths of i gaps after unit h, and subtract the
length of the first i gaps. Only indices with h+i ≤ p are used. -/
def displacement (D : One) (x : ℤ) (h i : ℕ) : ℤ :=
  x + D.u (h+i) - D.u h - D.u i

/-- A diagonal value 1−a below offset 2r must come from a unit. -/
theorem unit_of_diag {z : ℤ} (hz : z < 2*D.r) (hd : D.b (D.t+z) = 1-D.a) :
    D.b z = 1 := by
  have hp : 0 < D.b (D.t+z) := hd.symm ▸ sub_pos.mpr D.small
  have hl := D.term_le (D.t+z) (Nat.zero_le D.p)
  rw [D.u0, sub_zero] at hl
  have hm := D.eq_one (hp.trans_le hl)
  have hvanish (i : ℕ) (hi : i ∈ range (D.p+1)) (hne : i ≠ 0) :
      D.b (D.t+z-D.u i) = 0 := by
    have hu := Nat.le_of_lt_succ (mem_range.mp hi)
    have hpos := Nat.pos_of_ne_zero hne
    have hs := D.ub hu hpos
    have hlow : z-D.u i < D.r := by omega
    have hb : D.b (z-D.u i) = 0 := by
      apply (D.binary (hlow.trans D.ht)).resolve_right
      intro hb
      have hr := D.hr
      have ht := D.translated hb (by omega) hu hpos
      rw [D.u0, sub_zero, show D.t+(z-D.u i)+D.u i = D.t+z by omega, hd] at ht
      split at ht
      · have ha : D.a * 2 ≠ 1 := by simpa using D.no_reciprocal 2 (by decide)
        apply ha
        linarith
      · linarith [D.small]
    have hbin := D.low_binary hlow hb
    rw [← add_sub_assoc] at hbin
    apply hbin.resolve_right
    intro h
    have hh := (D.two_le (D.t+z) (Nat.zero_le _) hu hpos.ne).trans (D.mass_le _)
    rw [D.u0, sub_zero, h] at hh
    linarith
  unfold mass at hm
  rw [sum_eq_single_of_mem 0 (by simp) hvanish, D.u0, sub_zero, hd,
    add_sub_cancel_left] at hm
  exact mul_left_cancel₀ D.ha.ne' (show D.a * D.b z = D.a * 1 by linarith)

/-- The matrix at each already established displacement determines a
separate entry in the row for the next endpoint. -/
private theorem window_step {x : ℤ} {h j : ℕ} (hx : D.b x = 1)
    (hend : h+(j+1) ≤ D.p)
    (prev : ∀ i ≤ j, D.b (D.displacement x h i) = 1 ∧ D.displacement x h i < 2*D.r)
    (hlt : D.displacement x h (j+1) < 2*D.r) :
    D.b (D.displacement x h (j+1)) = 1 := by
  let n := D.t+x+D.u (h+(j+1))-D.u h
  have hj : j ≤ D.p := by omega
  have hj' : j+1 ≤ D.p := by omega
  have earlier (i : ℕ) (hi : i ≤ j) :
      D.b (n-D.u i) = if i = j then D.a else 0 := by
    obtain ⟨hb,hl⟩ := prev i hi
    have ht := D.translated hb hl hend (show h+i < h+(j+1) by omega)
    rw [show D.t+D.displacement x h i+D.u (h+(j+1))-D.u (h+i) = n-D.u i by
      unfold displacement n; omega] at ht
    simp only [ht, show h+(j+1) = h+i+1 ↔ i = j by omega]
  have hc : D.b (n-D.u j) = D.a := by simpa using earlier j le_rfl
  have hp : 0 < D.b (n-D.u j) := hc.symm ▸ D.ha
  have hm := D.eq_one (hp.trans_le (D.term_le n hj))
  have hlight : D.b (n-D.t) = 0 := by
    rw [show n-D.t = x+D.u (h+(j+1))-D.u h by unfold n; omega]
    exact D.unit_zero hx hend (by omega) (by omega)
  have hz (i : ℕ) (hi : i ∈ range (D.p+1)) (hne : i ∉ ({j,j+1} : Finset ℕ)) :
      D.b (n-D.u i) = 0 := by
    have hu := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [mem_insert, mem_singleton] at hne
    by_cases hij : i ≤ j
    · rw [earlier i hij, ite_eq_right (by omega)]
    have hji : j+1 < i := by omega
    have hsep := D.sep hji hu
    have hv : n-D.u i-D.t < D.r := by unfold n; unfold displacement at hlt; omega
    have hb : D.b (n-D.u i-D.t) = 0 := by
      apply (D.binary (hv.trans D.ht)).resolve_right
      intro hb
      have hr := D.hr
      have ht := D.translated hb (by omega) hu (show j < i by omega)
      rw [ite_eq_right (by omega), show D.t+(n-D.u i-D.t)+D.u i-D.u j = n-D.u j by omega,
        hc] at ht
      exact D.ha.ne' ht
    have hbin := D.low_binary hv hb
    rw [add_sub_cancel] at hbin
    apply hbin.resolve_right
    intro h1
    have hh := (D.two_le n hj hu (by omega)).trans (D.mass_le _)
    linarith
  have hs : ({j,j+1} : Finset ℕ) ⊆ range (D.p+1) := by
    simp [insert_subset_iff]; omega
  unfold mass at hm
  rw [← sum_subset hs hz, sum_pair (by omega), hc, hlight, mul_zero, add_zero] at hm
  apply D.unit_of_diag hlt
  rw [show D.t+D.displacement x h (j+1) = n-D.u (j+1) by unfold displacement n; omega]
  linarith

/-- The displacement of a block starting at a unit is a unit again if it
and every preceding displacement are strictly below twice the first gap.
No lower bound on the displacements is assumed. -/
theorem window_unit {x : ℤ} {h j : ℕ} (hx : D.b x = 1) (hend : h+j ≤ D.p)
    (hlt : ∀ i ≤ j, D.displacement x h i < 2*D.r) :
    D.b (D.displacement x h j) = 1 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => simpa [displacement, D.u0]
    | succ j =>
      apply D.window_step hx hend _ (hlt _ le_rfl)
      intro i hi
      exact ⟨ih i (by omega) (by omega) (fun k hk => hlt k (by omega)), hlt i (by omega)⟩

/-- The first displacement to leave the interval [0,2r) can only leave
through the upper endpoint. The last gap has no size restriction. -/
theorem window_nonneg {x : ℤ} {h j : ℕ} (hx : D.b x = 1) (hend : h+j ≤ D.p)
    (hlt : ∀ i < j, D.displacement x h i < 2*D.r) :
    0 ≤ D.displacement x h j := by
  by_contra! hn
  have hr := D.hr
  have hb := D.window_unit hx hend (fun i hi => by
    rcases hi.eq_or_lt with rfl | he
    · omega
    · exact hlt i he)
  rw [D.neg _ hn] at hb
  exact zero_ne_one hb

/-- A block of j gaps cannot have smaller total length than the prefix
if all its shorter prefixes have excess length below 2r. -/
theorem window_length {h j : ℕ} (hend : h+j ≤ D.p)
    (hlt : ∀ i < j, D.u (h+i)-D.u h < D.u i+2*D.r) :
    D.u j ≤ D.u (h+j)-D.u h := by
  have hn := D.window_nonneg D.b0 hend (fun i hi => by
    have := hlt i hi
    unfold displacement
    omega)
  unfold displacement at hn
  omega

/-- The gap word is lexicographically minimal among its suffixes when
compared up to the common length. If the first j gaps of a suffix agree
with the initial j gaps, its next gap is at least the initial next gap. -/
theorem lexicographic {h j : ℕ} (hend : h+(j+1) ≤ D.p)
    (heq : ∀ i < j, D.u (h+(i+1))-D.u (h+i) = D.u (i+1)-D.u i) :
    D.u (j+1)-D.u j ≤ D.u (h+(j+1))-D.u (h+j) := by
  have hpref (i : ℕ) (hi : i ≤ j) : D.u (h+i)-D.u h = D.u i := by
    induction i with
    | zero => simp [D.u0]
    | succ i ih =>
      have := ih (by omega)
      have := heq i hi
      omega
  have hr := D.hr
  have hn := D.window_length hend (fun i hi => by rw [hpref i (by omega)]; omega)
  have := hpref j le_rfl
  omega

/-- Any pair of consecutive gaps whose first gap is below 3r has
combined length at least that of the first two gaps. -/
theorem two_gap_bound {h : ℕ} (hend : h+2 ≤ D.p) (hfirst : D.u (h+1)-D.u h < 3*D.r) :
    D.u 2 ≤ D.u (h+2)-D.u h := by
  apply D.window_length hend
  intro i hi
  have hr := D.hr
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [Nat.add_zero, D.u0]; omega
  · rw [D.u1]; omega

/-- Every adjacent pair has combined length at least min(u₂,6r).
If the second gap is at most 5r, the initial pair is a shortest pair. -/
theorem two_gap_min {h : ℕ} (hend : h+2 ≤ D.p) :
    min (D.u 2) (6*D.r) ≤ D.u (h+2)-D.u h := by
  by_cases hl : D.u (h+1)-D.u h < 3*D.r
  · exact (min_le_left _ _).trans (D.two_gap_bound hend hl)
  by_cases hr : D.u (h+2)-D.u (h+1) < 3*D.r
  · apply (min_le_left _ _).trans
    have hh := D.symm h (by omega)
    have hm := D.symm (h+1) (by omega)
    have ht := D.symm (h+2) hend
    let k := D.p-(h+2)
    have ha : k+1 = D.p-(h+1) := by unfold k; omega
    have hb : k+2 = D.p-h := by unfold k; omega
    have hk : k+2 ≤ D.p := by omega
    have hf : D.u (k+1)-D.u k < 3*D.r := by rw [ha]; unfold k; omega
    have ht' := D.two_gap_bound hk hf
    rw [hb] at ht'
    unfold k at ht'
    omega
  · exact (min_le_right _ _).trans (by omega)

/-- A check using just the first j gaps. If each prefix through j has
length at most 2r more than the sum of the lengths of any two prefixes
whose gap counts add to its gap count, the j-gap prefix is shortest. -/
theorem shortest_prefix {j : ℕ}
    (hdefect : ∀ n ≤ j, ∀ i ≤ n, D.u n ≤ D.u i + D.u (n-i) + 2*D.r)
    {h : ℕ} (hend : h+j ≤ D.p) : D.u j ≤ D.u (h+j)-D.u h := by
  induction j using Nat.strong_induction_on generalizing h with
  | ind j ih =>
    by_contra! hbad
    apply hbad.not_ge
    apply D.window_length hend
    intro i hi
    by_cases hi0 : i = 0
    · rw [hi0, Nat.add_zero, D.u0]
      have := D.hr
      omega
    have htail := ih (j-i) (by omega) (fun n hn => hdefect n (by omega))
      (h := h+i) (by omega)
    rw [show h+i+(j-i) = h+j by omega] at htail
    have := hdefect j le_rfl i hi.le
    omega

end Letac.One
