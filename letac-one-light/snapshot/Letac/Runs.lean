module
public import Letac.Gaps

/-! Rigidity of the lengths of the runs of unit labels at spacing r. -/
@[expose] public section
noncomputable section
namespace Letac.One
open Finset
variable (D : One)

/-- The unit at index i ends a run. Only indices through p are used. -/
def cut (i : ℕ) : Prop := i = D.p ∨ D.u (i+1) ≠ D.u i + D.r

theorem at_r : D.b (D.t+D.r) = D.a := by
  have hr := D.hr
  simpa [D.u0, D.u1] using D.translated D.b0 (by omega) D.hp (by decide : 0 < 1)

/-- Past the end of a run all higher units sample binary coefficients,
which vanish because the diagonal already contributes a. -/
theorem cut_lower {i : ℕ} (hi : i ≤ D.p) (hc : D.cut i) :
    1 - D.a - D.a*D.b (D.r+D.u i) ≤ ∑ k ∈ range i, D.b (D.t+D.r+D.u i-D.u k) := by
  have hdiag : D.b (D.t+D.r+D.u i-D.u i) = D.a := by
    rw [add_sub_cancel_right, D.at_r]
  have he := D.eq_one (lt_of_lt_of_le (hdiag ▸ D.ha : 0 < D.b (D.t+D.r+D.u i-D.u i))
    (D.term_le (D.t+D.r+D.u i) hi))
  have hsum : (∑ k ∈ range (i+1), D.b (D.t+D.r+D.u i-D.u k)) =
      ∑ k ∈ range (D.p+1), D.b (D.t+D.r+D.u i-D.u k) := by
    apply sum_subset (range_mono (by omega))
    intro k hk hki
    rw [mem_range] at hk hki
    have hk' : k ≤ D.p := by omega
    have hsep : D.u i + D.r < D.u k := by
      have hs := D.step i (by omega)
      have hr := D.hr
      rcases hc with h | h
      · omega
      rcases eq_or_lt_of_le (show i+1 ≤ k by omega) with heq | hlt
      · rw [← heq]; omega
      · have := D.sep hlt hk'
        omega
    apply (D.binary (by omega)).resolve_right
    intro ho
    have hle := (D.two_le (D.t+D.r+D.u i) hi hk' (by omega)).trans (D.mass_le _)
    rw [hdiag,ho] at hle
    linarith [D.ha]
  unfold mass at he
  rw [← hsum, sum_range_succ, hdiag] at he
  rw [show D.t+D.r+D.u i-D.t = D.r+D.u i by omega] at he
  linarith

/-- A unit with a predecessor at distance r has zero contribution
strictly below the diagonal in the rows used in cut_lower. -/
theorem pred_zero {i k : ℕ} (hi : i ≤ D.p) (hk : k+1 < i)
    (he : D.u (k+1) = D.u k + D.r) :
    D.b (D.t+D.r+D.u i-D.u (k+1)) = 0 := by
  have hr := D.hr
  rw [show D.t+D.r+D.u i-D.u (k+1) = D.t+0+D.u i-D.u k by omega,
    D.translated D.b0 (by omega) hi (by omega), ite_eq_right (by omega)]

/-- At the end of the first run, only the first unit can supply
the contribution from units strictly below the diagonal. -/
theorem first_lower {n : ℕ} (hn : n ≤ D.p) (hc : D.cut n)
    (h0 : 0 < n) (h : ∀ j < n, D.u (j+1) = D.u j + D.r) :
    1 - D.a - D.a*D.b (D.r+D.u n) ≤ D.b (D.t+D.r+D.u n) := by
  have hl := D.cut_lower hn hc
  rw [sum_eq_single_of_mem 0 (mem_range.mpr h0), D.u0, sub_zero] at hl
  · exact hl
  · intro k hk hne
    rw [mem_range] at hk
    cases k with
    | zero => contradiction
    | succ k => exact D.pred_zero hn hk (h k (by omega))

/-- Before the first failure of the run pattern, each run is a
translate of the initial one, up to the index currently being tested. -/
theorem run_shift {n i k : ℕ}
    (h : ∀ j < n, D.u (j+1) = D.u j + D.r)
    (prev : ∀ j < i, D.cut j ↔ n+1 ∣ j+1)
    (hk : n+1 ∣ k) {l : ℕ} (hl : l ≤ n) (hli : k+l ≤ i) :
    D.u (k+l) = D.u k + D.u l := by
  induction l with
  | zero => simp [D.u0]
  | succ l ih =>
    have hs : D.u (k+l+1) = D.u (k+l) + D.r := by
      by_contra he
      have hd := (prev (k+l) (by omega)).mp (.inr he)
      have hb := Nat.le_of_dvd (Nat.succ_pos l) ((Nat.dvd_add_iff_right hk).mpr hd)
      omega
    rw [← Nat.add_assoc, hs, ih (by omega) (by omega), h l (by omega), add_assoc]

/-- In a prematurely terminated run, every contributing earlier unit
starts a complete run strictly before i. -/
theorem short_support {n i : ℕ}
    (hn : n ≤ D.p) (h : ∀ j < n, D.u (j+1) = D.u j + D.r)
    (hi : i ≤ D.p) (prev : ∀ j < i, D.cut j ↔ n+1 ∣ j+1)
    (hd : ¬ n+1 ∣ i+1) {k : ℕ} (hk : k < i)
    (hf : D.b (D.t+D.r+D.u i-D.u k) ≠ 0) :
    k+n < i ∧ D.u (k+n) = D.u k + D.u n := by
  have hdk : n+1 ∣ k := by
    cases k with
    | zero => exact dvd_zero _
    | succ k =>
      apply (prev k (by omega)).mp
      apply Or.inr
      intro he
      exact hf (D.pred_zero hi hk he)
  suffices ht : k+n < i from ⟨ht, D.run_shift h prev hdk le_rfl ht.le⟩
  by_contra hge
  have hne : k+n ≠ i := by
    rintro rfl
    exact hd ((Nat.dvd_add_iff_right hdk).mp (dvd_refl _))
  have hl : i-k < n := by omega
  have he := D.run_shift h prev hdk hl.le (by omega)
  rw [Nat.add_sub_of_le hk.le] at he
  have hr := D.hr
  apply hf
  rw [show D.t+D.r+D.u i-D.u k = D.t+0+D.u (i-k+1)-D.u 0 by
        rw [h _ hl,D.u0]; omega,
      D.translated D.b0 (by omega) (by omega) (by omega), ite_eq_right (by omega)]

/-- Moving from the first unit of each earlier full run to its last
one preserves its contribution in the row shifted by u n. The shifted
diagonal leaves too little mass for these contributions. -/
theorem no_short {n i : ℕ} (ha : 3*D.a < 1)
    (hn : n ≤ D.p) (h : ∀ j < n, D.u (j+1) = D.u j + D.r)
    (hl : 1 - D.a - D.a*D.b (D.r+D.u n) ≤ D.b (D.t+D.r+D.u n))
    (hi : i ≤ D.p) (prev : ∀ j < i, D.cut j ↔ n+1 ∣ j+1)
    (hc : D.cut i) : n+1 ∣ i+1 := by
  by_contra hd
  let f (k : ℕ) := D.b (D.t+D.r+D.u i-D.u k)
  let s := (range i).filter (fun k => f k ≠ 0)
  let N := D.t+D.r+D.u n+D.u i
  let g (k : ℕ) := D.b (N-D.u k)
  have hs : ∀ k ∈ s, k+n < i ∧ D.u (k+n) = D.u k + D.u n := by
    intro k hk
    obtain ⟨hk,hf⟩ := mem_filter.mp hk
    exact D.short_support hn h hi prev hd (mem_range.mp hk) hf
  have hsub : s.image (fun k => k+n) ⊆ range i := by
    intro l hm
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
    exact mem_range.mpr (hs k hk).1
  have hsum : 1 - D.a - D.a*D.b (D.r+D.u i) ≤ ∑ k ∈ range i, g k := by
    calc
      _ ≤ ∑ k ∈ range i, f k := D.cut_lower hi hc
      _ = ∑ k ∈ s, f k := (sum_filter_ne_zero (range i)).symm
      _ = ∑ k ∈ s.image (fun k => k+n), g k := by
        rw [sum_image (fun _ _ _ _ he => Nat.add_right_cancel he)]
        apply sum_congr rfl
        intro k hk
        dsimp only [f,g,N]
        rw [(hs k hk).2]
        congr 1
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => D.bn _)
  have hle : (∑ k ∈ range (i+1), g k) ≤ D.mass N :=
    (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : i+1 ≤ D.p+1))
      (fun _ _ _ => D.bn _)).trans (le_add_of_nonneg_right (mul_nonneg D.ha.le (D.bn _)))
  have hdiag : g i = D.b (D.t+D.r+D.u n) := by simp [g,N]
  rw [sum_range_succ, hdiag] at hle
  -- The two light contributions share one earlier total, so their
  -- combined cost is at most a, even if one of them is a full unit.
  have hni : n ≠ i := by
    intro hn'
    exact hd (hn' ▸ dvd_refl _)
  have ht := (D.two_le (D.r+D.u n+D.u i) hn hi hni).trans (D.mass_le _)
  rw [show D.r+D.u n+D.u i-D.u n = D.r+D.u i by omega,add_sub_cancel_right] at ht
  linarith [D.mass_le N, mul_le_mul_of_nonneg_left ht D.ha.le]

theorem no_long {n i : ℕ} (ha : 3*D.a < 1)
    (h0 : 0 < n) (h : ∀ j < n, D.u (j+1) = D.u j + D.r)
    (hl : 1 - D.a - D.a*D.b (D.r+D.u n) ≤ D.b (D.t+D.r+D.u n))
    (hi : i ≤ D.p) (prev : ∀ j < i, D.cut j ↔ n+1 ∣ j+1)
    (hd : n+1 ∣ i+1) : D.cut i := by
  by_contra hc
  have hip : i+1 ≤ D.p := by
    have hne : i ≠ D.p := fun he => hc (.inl he)
    omega
  have hs : D.u (i+1) = D.u i + D.r := by
    by_contra hne
    exact hc (.inr hne)
  have hn := Nat.le_of_dvd (Nat.succ_pos i) hd
  have hk : n+1 ∣ i-n := by
    rw [show i-n = i+1-(n+1) by omega]
    exact Nat.dvd_sub hd (dvd_refl _)
  have he := D.run_shift h prev hk le_rfl (by omega)
  rw [Nat.sub_add_cancel (by omega)] at he
  have hr := D.hr
  have hz := D.translated D.b0 (by omega) hip (show i-n < i+1 by omega)
  rw [ite_eq_right (by omega),
    show D.t+0+D.u (i+1)-D.u (i-n) = D.t+D.r+D.u n by omega] at hz
  linarith [mul_le_mul_of_nonneg_left (D.bound (D.r+D.u n)) D.ha.le]

/-- All maximal runs at spacing r have the same number L of units.
The longer gaps occur precisely after every L units. -/
theorem equal_runs (ha' : 3*D.a ≤ 1) :
    ∃ L : ℕ, 2 ≤ L ∧ L ∣ D.p+1 ∧
      ∀ i < D.p, D.u (i+1) = D.u i + D.r ↔ ¬ L ∣ i+1 := by
  classical
  have ha : 3*D.a < 1 := ha'.lt_of_ne (by
    rw [mul_comm]; simpa using D.no_reciprocal 3 (by decide))
  have hex : ∃ i, i ≤ D.p ∧ D.cut i := ⟨D.p,le_rfl,.inl rfl⟩
  let n := Nat.find hex
  obtain ⟨hn,hc⟩ : n ≤ D.p ∧ D.cut n := Nat.find_spec hex
  have h0 : 0 < n := by
    by_contra hz
    rw [show n = 0 by omega] at hc
    rcases hc with he | he
    · have := D.hp
      omega
    · exact he (by simp [D.u1,D.u0])
  have h : ∀ j < n, D.u (j+1) = D.u j + D.r := by
    intro j hj
    by_contra he
    exact Nat.find_min hex hj ⟨by omega,.inr he⟩
  have hl := D.first_lower hn hc h0 h
  have hall : ∀ i ≤ D.p, D.cut i ↔ n+1 ∣ i+1 := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have prev : ∀ j < i, D.cut j ↔ n+1 ∣ j+1 := fun j hj => ih j hj (by omega)
      exact ⟨D.no_short ha hn h hl hi prev, D.no_long ha h0 h hl hi prev⟩
  refine ⟨n+1,by omega,(hall D.p le_rfl).mp (.inl rfl),?_⟩
  intro i hi
  rw [← hall i hi.le]
  simp [cut,hi.ne]

end Letac.One
