module
public import Letac.Runs
public import Letac.Alternating
public import Letac.Windows

/-! Geometry and the light contribution at a first short run. -/
public section
noncomputable section
namespace Letac.One
open Finset
variable (D : One)

theorem cut_reflect {k : ℕ} (hk : k < D.p) (hc : D.cut k) : D.cut (D.p-k-1) := by
  have h0 := D.symm k hk.le
  have h1 := D.symm (k+1) hk
  rw [show D.p-(k+1) = D.p-k-1 by omega] at h1
  right
  rcases hc with hc | hc
  · omega
  rw [show D.p-k-1+1 = D.p-k by omega]
  omega

theorem short_location {n i : ℕ} (hn : n ≤ D.p)
    (h : ∀ j < n, D.u (j+1) = D.u j + D.r)
    (hi : i ≤ D.p) (prev : ∀ j < i, D.cut j ↔ n+1 ∣ j+1)
    (he : D.cut i) (hd : ¬ n+1 ∣ i+1) :
    n < i ∧ i < D.p ∧ ∃ s, n < s ∧ s ≤ i ∧ s ≤ D.p-i ∧ D.u i = D.u s + D.u (i-s) ∧ i-s < n := by
  have hni : n < i := by
    rcases lt_trichotomy i n with hlt | heq | hgt
    · rcases he with he | he
      · omega
      · exact (he (h i hlt)).elim
    · exact (hd (heq ▸ dvd_refl _)).elim
    · exact hgt
  let q := (i+1) % (n+1)
  have hq : q ≠ 0 := fun hh => hd (Nat.dvd_of_mod_eq_zero hh)
  have hq' : q < n+1 := Nat.mod_lt _ (by omega)
  let s := i+1-q
  have hs : n+1 ∣ s := Nat.dvd_sub_mod _
  have hsn := Nat.le_of_dvd (show 0 < s by unfold s; omega) hs
  have hsi : s ≤ i := by unfold s; omega
  have hs' : D.cut (s-1) := (prev _ (by omega : s-1 < i)).mpr (by rwa [Nat.sub_add_cancel (by omega)])
  have hrev := D.cut_reflect (by omega : s-1 < D.p) hs'
  rw [show D.p-(s-1)-1 = D.p-s by omega] at hrev
  have hstart : s ≤ D.p-i := by
    by_contra! hbad
    have hprior : n+1 ∣ D.p-i := by
      by_cases hip : i = D.p
      · rw [hip,Nat.sub_self]; exact dvd_zero _
      have hv := (prev _ (by omega : D.p-i-1 < i)).mp (D.cut_reflect (by omega) he)
      rwa [Nat.sub_add_cancel (by omega)] at hv
    have hv := (prev _ (by omega : D.p-s < i)).mp hrev
    have hu := Nat.dvd_sub hv hprior
    rw [show D.p-s+1-(D.p-i) = q by unfold s; omega] at hu
    have := Nat.le_of_dvd (by omega : 0 < q) hu
    omega
  have hlt : i-s < n := by unfold s; omega
  have heq := D.run_shift h prev hs hlt.le (by omega : s+(i-s) ≤ i)
  rw [Nat.add_sub_of_le hsi] at heq
  exact ⟨hni,by omega,s,by omega,hsi,hstart,heq,hlt⟩

theorem index_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ D.p) : D.u i ≤ D.u j := by
  rcases hij.eq_or_lt with he | he
  · rw [he]
  · have := D.sep he hj
    have := D.hr
    omega

/-- Earlier units in the initial run see a difference of unit labels.
All later ones sample a binary coefficient. -/
theorem short_coeff {n i : ℕ} (_hn : n ≤ D.p)
    (h : ∀ j < n, D.u (j+1) = D.u j + D.r)
    (hi : i ≤ D.p) (hni : n < i)
    (ht : D.r+D.u n < D.t) (hz : D.r+D.u i < D.t+(D.r+D.u n)) :
    D.b (D.r+D.u i) = 0 ∨ D.b (D.r+D.u i) = 1 ∨ D.b (D.r+D.u i) = 1-D.a := by
  let z := D.r+D.u i
  by_cases hzero : D.b z = 0
  · exact .inl hzero
  have hpos := (D.bn z).lt_of_ne (Ne.symm hzero)
  have hle := D.term_le z (Nat.zero_le _)
  rw [D.u0,sub_zero] at hle
  have he := D.eq_one (hpos.trans_le hle)
  have hall (k : ℕ) (hk : k ∈ range (D.p+1)) (hne : k ≠ 0) : D.b (z-D.u k) = 0 := by
    have hkp := Nat.le_of_lt_succ (mem_range.mp hk)
    by_cases hkn : k ≤ n
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hs := h j (by omega)
      rw [show z-D.u (j+1) = 0+D.u i-D.u j by unfold z; omega]
      exact D.unit_zero D.b0 hi (by omega) (by omega)
    · have hs := D.sep (by omega : n < k) hkp
      have hu := D.two_le z (Nat.zero_le _) hkp hne.symm
      rw [D.u0,sub_zero] at hu
      exact (D.binary (by unfold z; omega)).resolve_right (by linarith)
  unfold mass at he
  rw [sum_eq_single_of_mem 0 (by simp) hall,D.u0,sub_zero] at he
  rcases D.binary (by unfold z; omega : z-D.t < D.t) with he' | he'
  · rw [he',mul_zero,add_zero] at he
    exact .inr (.inl he)
  · rw [he',mul_one] at he
    exact .inr (.inr (show D.b z = 1-D.a by linarith))

theorem short_inputs (hor : D.u D.p ≤ 2*D.t) {n i : ℕ} (hn : n ≤ D.p)
    (h : ∀ j < n, D.u (j+1) = D.u j + D.r)
    (hi : i ≤ D.p) (prev : ∀ j < i, D.cut j ↔ n+1 ∣ j+1)
    (he : D.cut i) (hd : ¬ n+1 ∣ i+1) :
    D.r+D.u n < D.t ∧ 0 < 1-D.a-D.a*D.b (D.r+D.u i) := by
  obtain ⟨hni,_,s,hns,hsi,hs,hu,hl⟩ := D.short_location hn h hi prev he hd
  have hm := D.index_mono hs (by omega)
  have hr := D.symm i hi
  have hp := D.index_mono hsi hi
  have hs' := D.off s (by omega)
  have ht := D.sep hns (by omega)
  have hv := D.sep hl hn
  have hpos := D.hr
  have hxt : D.r+D.u n < D.t := by omega
  refine ⟨hxt,?_⟩
  have hm' : 0 ≤ 1-D.a-D.a*D.b (D.r+D.u i) := by
    have hs0 := single_le_sum (f := fun k => D.b (D.t+D.r+D.u i-D.u k))
      (fun _ _ => D.bn _) (show i ∈ range (D.p+1) from mem_range.mpr (by omega))
    rw [add_sub_cancel_right, D.first_gap_mass] at hs0
    have hv' := D.mass_le (D.t+D.r+D.u i)
    unfold mass at hv'
    rw [show D.t+D.r+D.u i-D.t = D.r+D.u i by omega] at hv'
    linarith
  refine hm'.lt_of_ne ?_
  have hq : D.a * 2 ≠ 1 := by simpa using D.no_reciprocal 2 (by decide)
  rcases D.short_coeff hn h hi hni hxt (by omega) with h1 | h1 | h1
  · rw [h1]; linarith [D.small]
  · rw [h1]; intro e; exact hq (by linarith)
  · rw [h1]; nlinarith [mul_pos (sub_pos.mpr D.small) (sub_pos.mpr D.small)]

/-- A suffix agreeing with the initial run cannot extend it. -/
theorem no_long_lex {n i : ℕ} (hn : n ≤ D.p) (hc : D.cut n)
    (h : ∀ j < n, D.u (j+1) = D.u j + D.r)
    (hi : i ≤ D.p) (prev : ∀ j < i, D.cut j ↔ n+1 ∣ j+1)
    (hd : n+1 ∣ i+1) : D.cut i := by
  by_contra he
  have hip : i < D.p := lt_of_le_of_ne hi (fun e => he (.inl e))
  have hsm : D.u (i+1) = D.u i+D.r := by by_contra e; exact he (.inr e)
  have hni := Nat.le_of_dvd (Nat.succ_pos i) hd
  have hk : n+1 ∣ i-n := by
    rw [show i-n = i+1-(n+1) by omega]
    exact Nat.dvd_sub hd (dvd_refl _)
  have hpref (k : ℕ) (hk' : k < n) :
      D.u (i-n+(k+1))-D.u (i-n+k) = D.u (k+1)-D.u k := by
    rw [D.run_shift h prev hk hk' (by omega), D.run_shift h prev hk hk'.le (by omega)]
    simp
  have hx := D.lexicographic (by omega : i-n+(n+1) ≤ D.p) hpref
  rw [show i-n+(n+1)=i+1 by omega, show i-n+n=i by omega] at hx
  have hs := D.step n (by omega)
  rcases hc with hc | hc <;> omega

end Letac.One
