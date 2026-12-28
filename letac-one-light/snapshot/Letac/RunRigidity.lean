module
public import Letac.Runs
public import Letac.Alternating

/-!
At a premature run end, compare the rows shifted by the first gap r and
by x, the first missing multiple of r. Reflection of the units also
bounds the column sums of the shifted matrix. This forces the earlier
columns in the second row to reproduce the first row's sum exactly.
-/
public section
noncomputable section
namespace Letac.One
open Finset
variable (D : One)

/-- The lower bound at a cut is an equality, since the diagonal and
light contributions already account for the difference. -/
private theorem cut_exact {i : ℕ} (hi : i ≤ D.p) (hc : D.cut i) :
    (∑ k ∈ range i, D.b (D.t+D.r+D.u i-D.u k)) = 1-D.a-D.a*D.b (D.r+D.u i) := by
  refine le_antisymm ?_ (D.cut_lower hi hc)
  let N := D.t+D.r+D.u i
  have h := sum_le_sum_of_subset_of_nonneg (f := fun k => D.b (N-D.u k))
    (range_mono (by omega : i+1 ≤ D.p+1)) (fun _ _ _ => D.bn _)
  have hl := D.mass_le N
  unfold N at h hl
  unfold mass at hl
  rw [sum_range_succ, add_sub_cancel_right,D.at_r] at h
  rw [show D.t+D.r+D.u i-D.t = D.r+D.u i by omega] at hl
  linarith

private theorem first_exact {n : ℕ} (hn : n ≤ D.p) (hc : D.cut n)
    (h0 : 0 < n) (h : ∀ j < n, D.u (j+1) = D.u j + D.r) :
    D.b (D.t+D.r+D.u n) = 1-D.a-D.a*D.b (D.r+D.u n) := by
  have hs := D.cut_exact hn hc
  rw [sum_eq_single_of_mem 0 (mem_range.mpr h0), D.u0, sub_zero] at hs
  · exact hs
  · intro k hk hne
    rw [mem_range] at hk
    cases k with
    | zero => contradiction
    | succ k => exact D.pred_zero hn hk (h k (by omega))

private theorem past_cut {n k : ℕ} (hc : D.cut n) (hlt : n < k) (hk : k ≤ D.p) :
    D.r+D.u n < D.u k := by
  have hs := D.step n (by omega)
  have hr := D.hr
  rcases hc with h | h
  · omega
  rcases eq_or_lt_of_le (show n+1 ≤ k by omega) with heq | hlt
  · rw [← heq]; omega
  · have := D.sep hlt hk
    omega

/-- Deleting binary summands from a flat row leaves a binary remainder. -/
private theorem trim_binary (N : ℤ) {l : ℕ} (hl : l ≤ D.p+1)
    (hb : ∀ k ≤ D.p, l ≤ k → D.b (N-D.u k) = 0 ∨ D.b (N-D.u k) = 1) :
    let y := (∑ j ∈ range l, D.b (N-D.u j)) + D.a*D.b (N-D.t)
    y = 0 ∨ y = 1 := by
  let y := (∑ j ∈ range l, D.b (N-D.u j)) + D.a*D.b (N-D.t)
  have hyn : 0 ≤ y := add_nonneg (sum_nonneg (fun _ _ => D.bn _))
    (mul_nonneg D.ha.le (D.bn _))
  by_cases hz : y = 0
  · exact Or.inl hz
  have hs : (∑ j ∈ range l, D.b (N-D.u j)) =
      ∑ j ∈ range (D.p+1), D.b (N-D.u j) := by
    apply sum_subset (range_mono hl)
    intro k hk hkn
    have hkp := Nat.le_of_lt_succ (mem_range.mp hk)
    apply (hb k hkp (by rw [mem_range] at hkn; omega)).resolve_right
    intro hk1
    have hsub : insert k (range l) ⊆ range (D.p+1) :=
      insert_subset_iff.mpr ⟨hk,range_mono hl⟩
    have h := sum_le_sum_of_subset_of_nonneg (f := fun j => D.b (N-D.u j)) hsub
      (fun _ _ _ => D.bn _)
    rw [sum_insert hkn, hk1] at h
    have hm := D.mass_le N
    unfold mass at hm
    unfold y at hyn hz
    exact hz (by linarith)
  have he : y = D.mass N := by unfold y mass; rw [hs]
  change y = 0 ∨ y = 1
  rw [he]
  exact D.flat _

/-- For a shift w smaller than the first missing multiple of r,
subtract the two rows separated by r. All but one initial-run terms
cancel, and every term past that run is binary. -/
private theorem prefix_lower {n : ℕ} (hn : n ≤ D.p) (hc : D.cut n)
    (h : ∀ j < n, D.u (j+1) = D.u j + D.r)
    {w : ℤ} (hw : w < D.r+D.u n) (ht : w-D.r < D.t)
    (hz : D.b w = 0) (hp : 0 < D.b (D.t+w)) : D.a ≤ D.b (D.t+w) := by
  have h₁ := D.trim_binary (D.t+w) (Nat.succ_le_succ hn) (by
    intro k hk hl
    have := D.past_cut hc hl hk
    exact D.binary (by omega))
  have h₂ := D.trim_binary (D.t+(w-D.r)) (show n ≤ D.p+1 by omega) (by
    intro k hk hl
    apply D.binary
    rcases hl.eq_or_lt with he | hh
    · rw [← he]; omega
    · have := D.sep hh hk; have := D.hr; omega)
  dsimp only at h₁ h₂
  have hs : (∑ j ∈ range n, D.b (D.t+w-D.u (j+1))) =
      ∑ j ∈ range n, D.b (D.t+(w-D.r)-D.u j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [h j (mem_range.mp hj)]
    congr 1
    omega
  rw [sum_range_succ', hs, D.u0, sub_zero, add_sub_cancel_left, hz, mul_zero, add_zero] at h₁
  rw [add_sub_cancel_left] at h₂
  have hs0 : 0 ≤ ∑ j ∈ range n, D.b (D.t+(w-D.r)-D.u j) :=
    sum_nonneg (fun _ _ => D.bn _)
  rcases D.binary ht with hb | hb <;> rw [hb] at h₂ <;>
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> linarith [D.small,D.ha]

private theorem run_row_le (x : ℤ) {i j k : ℕ} (hi : i ≤ D.p) (hj : j ≤ D.p)
    (hk : k ≤ D.p) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    D.b (D.t+x) + D.b (D.t+x+D.u i-D.u j) + D.b (D.t+x+D.u i-D.u k) ≤ 1 := by
  let N := D.t+x+D.u i
  have hs : ({i,j,k} : Finset ℕ) ⊆ range (D.p+1) := by
    simp [insert_subset_iff]; omega
  have h := sum_le_sum_of_subset_of_nonneg (f := fun m => D.b (N-D.u m)) hs
    (fun _ _ _ => D.bn _)
  have hle : (∑ m ∈ range (D.p+1), D.b (N-D.u m)) ≤ D.mass N :=
    le_add_of_nonneg_right (mul_nonneg D.ha.le (D.bn _))
  rw [add_assoc]
  simpa [N,hij,hik,hjk] using h.trans (hle.trans (D.mass_le N))

/-- The same three-term estimate holds in a column by reflection. -/
private theorem run_col_le (x : ℤ) {i j k : ℕ} (hi : i ≤ D.p) (hj : j ≤ D.p)
    (hk : k ≤ D.p) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    D.b (D.t+x) + D.b (D.t+x+D.u j-D.u i) + D.b (D.t+x+D.u k-D.u i) ≤ 1 := by
  have h := D.run_row_le x (i := D.p-i) (j := D.p-j) (k := D.p-k)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [D.symm i hi, D.symm j hj, D.symm k hk,
    show D.t+x+(D.u D.p-D.u i)-(D.u D.p-D.u j) = D.t+x+D.u j-D.u i by omega,
    show D.t+x+(D.u D.p-D.u i)-(D.u D.p-D.u k) = D.t+x+D.u k-D.u i by omega] at h
  exact h

/-- When x itself is a unit of the partner, the diagonal and the
contribution one gap below it exhaust a row. -/
private theorem run_next {n : ℕ} (hn : n ≤ D.p) (hc : D.cut n)
    (h0 : 0 < n) (h : ∀ j < n, D.u (j+1) = D.u j + D.r)
    {x : ℤ} (hx : x = D.r+D.u n) (hb : D.b x = 1) :
    2*D.a < 1 ∧ D.b (D.t+x) = 1-2*D.a ∧ D.b (D.t+x+D.r) = 2*D.a := by
  have hd : D.b (D.t+x) = 1-2*D.a := by
    rw [hx, ← add_assoc, D.first_exact hn hc h0 h, ← hx, hb]
    ring
  have ha : 2*D.a < 1 := by
    refine lt_of_le_of_ne (by linarith [D.bn (D.t+x)]) ?_
    intro he
    have := D.no_reciprocal 2 (by decide)
    norm_num at this
    exact this (by linarith)
  refine ⟨ha,hd,?_⟩
  let N := D.t+x+D.r
  have hr := D.hr
  have hd1 : D.b (N-D.u 1) = 1-2*D.a := by simp [N,D.u1,hd]
  have hpos : 0 < D.b (N-D.u 1) := by linarith
  have he := D.eq_one (hpos.trans_le (D.term_le N D.hp))
  have hz := D.unit_zero hb D.hp (Nat.zero_le _) (by decide)
  rw [D.u1, D.u0, sub_zero] at hz
  have hs : ({0,1} : Finset ℕ) ⊆ range (D.p+1) := by
    have := D.hp
    simp [insert_subset_iff]
    omega
  have hrest (k : ℕ) (hk : k ∈ range (D.p+1)) (hne : k ∉ ({0,1} : Finset ℕ)) :
      D.b (N-D.u k) = 0 := by
    have hkp := Nat.le_of_lt_succ (mem_range.mp hk)
    have hkg : 1 < k := by simp at hne; omega
    rcases le_or_gt k n with hkn | hkn
    · have h₁ := h (k-2) (by omega)
      have h₂ := h (k-1) (by omega)
      rw [show k-2+1 = k-1 by omega] at h₁
      rw [show k-1+1 = k by omega] at h₂
      rw [show N-D.u k = D.t+0+D.u n-D.u (k-2) by unfold N; omega,
        D.translated D.b0 (by omega) hn (by omega), ite_eq_right (by omega)]
    · have hl := D.past_cut hc hkn hkp
      have hw := D.unit_zero hb D.hp hkp (by omega)
      rw [D.u1] at hw
      have hy := D.low_binary (by omega : x+D.r-D.u k < D.r) hw
      rw [show D.t+(x+D.r-D.u k) = N-D.u k by unfold N; omega] at hy
      apply hy.resolve_right
      intro ho
      have ht := (D.two_le N D.hp hkp (by omega)).trans (D.mass_le _)
      linarith
  rw [mass, ← sum_subset hs hrest, sum_pair (by decide), D.u0, sub_zero, hd1,
    show N-D.t = x+D.r by unfold N; omega, hz] at he
  unfold N at he
  linarith

private theorem short_start {n i k : ℕ} (hi : i ≤ D.p)
    (prev : ∀ j < i, D.cut j ↔ n+1 ∣ j+1) (hk : k < i)
    (hf : D.b (D.t+D.r+D.u i-D.u k) ≠ 0) : n+1 ∣ k := by
  cases k with
  | zero => exact dvd_zero _
  | succ k =>
    exact (prev k (by omega)).mp (.inr (fun he => hf (D.pred_zero hi hk he)))

/-- The contribution from an earlier full run cannot fit into a column
already filled by its diagonal and its starting unit. -/
private theorem short_unit {n i k : ℕ} (hn : n ≤ D.p) (hcn : D.cut n) (h0 : 0 < n)
    (h : ∀ j < n, D.u (j+1) = D.u j + D.r) (hi : i ≤ D.p)
    {x : ℤ} (hx : x = D.r+D.u n) (ht : x < D.t)
    (hl : k+n < i) (hu : D.u (k+n) = D.u k + D.u n)
    (hf : D.b (D.t+x+D.u i-D.u (k+n)) ≠ 0) : D.b x = 1 := by
  apply (D.binary ht).resolve_left
  intro hz
  have hd : D.b (D.t+x) = 1-D.a := by
    rw [hx, ← add_assoc, D.first_exact hn hcn h0 h, ← hx, hz]
    ring
  have hs := D.run_col_le x (i := k+n) (j := k) (k := i)
    (by omega) (by omega) hi (by omega) (by omega) (by omega)
  rw [hd, show D.t+x+D.u k-D.u (k+n) = D.t+D.r by omega, D.at_r] at hs
  exact hf (le_antisymm (by linarith) (D.bn _))

/-- Only earlier run ends contribute below the diagonal. The exceptional
case of an immediate predecessor would fill the whole row, contradicting
the known nonzero term from an earlier run end. -/
private theorem short_end {n i l : ℕ} (hi : i ≤ D.p)
    (prev : ∀ j < i, D.cut j ↔ n+1 ∣ j+1)
    {x : ℤ} (hd : D.b (D.t+x) = 1-2*D.a) (hs : D.b (D.t+x+D.r) = 2*D.a)
    (hl : l < i) (hcl : n+1 ∣ l+1)
    (hf : D.b (D.t+x+D.u i-D.u l) ≠ 0) {j : ℕ} (hj : j < i)
    (hg : D.b (D.t+x+D.u i-D.u j) ≠ 0) : n+1 ∣ j+1 := by
  by_contra hne
  have he : D.u (j+1) = D.u j + D.r := by
    by_contra hh
    exact hne ((prev j hj).mp (.inr hh))
  rcases eq_or_lt_of_le (show j+1 ≤ i by omega) with hji | hji
  · have hjl : j ≠ l := by rintro rfl; contradiction
    have ht := D.run_row_le x hi (show j ≤ D.p by omega) (show l ≤ D.p by omega)
      (by omega) (by omega) hjl
    rw [hji] at he
    rw [hd, show D.t+x+D.u i-D.u j = D.t+x+D.r by omega, hs] at ht
    exact hf (le_antisymm (by linarith) (D.bn _))
  · have ht := D.run_col_le x (show j ≤ D.p by omega) (show j+1 ≤ D.p by omega) hi
      (by omega) (by omega) (by omega)
    rw [hd, show D.t+x+D.u (j+1)-D.u j = D.t+x+D.r by omega, hs] at ht
    exact hg (le_antisymm (by linarith) (D.bn _))

/-- Shifting a contributing start to its end is a bijection between
the nonzero terms below the diagonal in the two rows. -/
private theorem shift_sum {n i : ℕ} (hn : n ≤ D.p)
    (h : ∀ j < n, D.u (j+1) = D.u j + D.r)
    (hi : i ≤ D.p) (prev : ∀ j < i, D.cut j ↔ n+1 ∣ j+1)
    (hd : ¬ n+1 ∣ i+1) {x : ℤ} (hx : x = D.r+D.u n)
    (hend : ∀ j < i, D.b (D.t+x+D.u i-D.u j) ≠ 0 → n+1 ∣ j+1) :
    (∑ k ∈ range i, D.b (D.t+D.r+D.u i-D.u k)) =
      ∑ k ∈ range i, D.b (D.t+x+D.u i-D.u k) := by
  let f (k : ℕ) := D.b (D.t+D.r+D.u i-D.u k)
  let g (k : ℕ) := D.b (D.t+x+D.u i-D.u k)
  have hs (k : ℕ) (hk : k ∈ (range i).filter (fun k => f k ≠ 0)) :
      k+n < i ∧ f k = g (k+n) := by
    obtain ⟨hk,hf⟩ := mem_filter.mp hk
    obtain ⟨hl,hu⟩ := D.short_support hn h hi prev hd (mem_range.mp hk) hf
    refine ⟨hl,?_⟩
    unfold f g
    congr 1
    omega
  change (∑ k ∈ range i, f k) = ∑ k ∈ range i, g k
  rw [← sum_filter_ne_zero (range i), ← sum_filter_ne_zero (range i)]
  refine sum_bij (fun k _ => k+n) ?_ ?_ ?_ ?_
  · intro k hk
    refine mem_filter.mpr ⟨mem_range.mpr (hs k hk).1,?_⟩
    rw [← (hs k hk).2]
    exact (mem_filter.mp hk).2
  · intro j _ k _ he
    exact Nat.add_right_cancel he
  · intro j hj
    obtain ⟨hj,hg⟩ := mem_filter.mp hj
    have hji := mem_range.mp hj
    have hdj := hend j hji hg
    have hnj := Nat.le_of_dvd (Nat.succ_pos j) hdj
    have hdk : n+1 ∣ j-n := by
      rw [show j-n = j+1-(n+1) by omega]
      exact Nat.dvd_sub hdj (dvd_refl _)
    have hu := D.run_shift h prev hdk le_rfl (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hu
    have hf : f (j-n) = g j := by unfold f g; congr 1; omega
    exact ⟨j-n,mem_filter.mpr ⟨mem_range.mpr (by omega),hf ▸ hg⟩,by omega⟩
  · exact fun k hk => (hs k hk).2

/-- At the shifted total the diagonal and lower entries now sum to
2−3a. A positive upper entry would add at least a. With no such entry
the total forces a=1/3. -/
private theorem shift_impossible {n i : ℕ} (hn : n ≤ D.p) (hcn : D.cut n)
    (h : ∀ j < n, D.u (j+1) = D.u j + D.r) (hi : i ≤ D.p)
    {x : ℤ} (hx : x = D.r+D.u n) (ht : x < D.t) (hb : D.b x = 1)
    (ha : 2*D.a < 1) (hd : D.b (D.t+x) = 1-2*D.a)
    (hs : (∑ j ∈ range i, D.b (D.t+x+D.u i-D.u j)) = 1-D.a) : False := by
  let N := D.t+x+D.u i
  have hr := D.hr
  have hsum : (∑ j ∈ range (i+1), D.b (N-D.u j)) = 2-3*D.a := by
    unfold N
    rw [sum_range_succ, hs, add_sub_cancel_right, hd]
    ring
  have hsub : range (i+1) ⊆ range (D.p+1) := range_mono (by omega)
  have he : (∑ j ∈ range (i+1), D.b (N-D.u j)) =
      ∑ j ∈ range (D.p+1), D.b (N-D.u j) := by
    apply sum_subset hsub
    intro k hk hki
    have hkp := Nat.le_of_lt_succ (mem_range.mp hk)
    have hik : i < k := by rw [mem_range] at hki; omega
    by_contra hne
    have hp := lt_of_le_of_ne (D.bn _) (Ne.symm hne)
    have hlow : D.a ≤ D.b (N-D.u k) := by
      rw [show N-D.u k = D.t+(x+D.u i-D.u k) by unfold N; omega] at hp ⊢
      have := D.sep hik hkp
      exact D.prefix_lower hn hcn h (by omega) (by omega) (D.unit_zero hb hi hkp hik.ne) hp
    have hsub' : insert k (range (i+1)) ⊆ range (D.p+1) := insert_subset_iff.mpr ⟨hk,hsub⟩
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun j => D.b (N-D.u j)) hsub'
      (fun _ _ _ => D.bn _)
    rw [sum_insert hki, hsum] at hle
    have hmass := D.mass_le N
    unfold mass at hmass
    linarith [mul_nonneg D.ha.le (D.bn (N-D.t))]
  have hi0 : i ≠ 0 := by
    intro hz
    rw [hz, range_zero, sum_empty] at hs
    linarith [D.small]
  have hz := D.unit_zero hb hi (Nat.zero_le _) hi0
  rw [D.u0, sub_zero] at hz
  have hm : D.mass N = 2-3*D.a := by
    rw [mass, ← he, hsum, show N-D.t = x+D.u i by unfold N; omega, hz, mul_zero, add_zero]
  have hone := D.eq_one (show 0 < D.mass N by linarith)
  have := D.no_reciprocal 3 (by decide)
  norm_num at this
  exact this (by linarith)

/-- A first premature end is impossible whenever the first missing
multiple is below t and the earlier units must supply a positive amount
in the row at t+r+u i. -/
theorem no_premature {n i : ℕ}
    (hn : n ≤ D.p) (hcn : D.cut n) (h0 : 0 < n)
    (h : ∀ j < n, D.u (j+1) = D.u j + D.r)
    (hi : i ≤ D.p) (prev : ∀ j < i, D.cut j ↔ n+1 ∣ j+1)
    (hci : D.cut i) (hd : ¬ n+1 ∣ i+1)
    (_hor : 2*D.t ≥ D.u D.p) (ht : D.r+D.u n < D.t)
    (hpos : 0 < 1-D.a-D.a*D.b (D.r+D.u i)) : False := by
  let x := D.r+D.u n
  have hs := D.cut_exact hi hci
  obtain ⟨k,hk,hf⟩ : ∃ k < i, D.b (D.t+D.r+D.u i-D.u k) ≠ 0 := by
    by_contra! hz
    rw [sum_eq_zero (fun k hk => hz k (mem_range.mp hk))] at hs
    exact hpos.ne hs
  obtain ⟨hl,hu⟩ := D.short_support hn h hi prev hd hk hf
  have hg : D.b (D.t+x+D.u i-D.u (k+n)) ≠ 0 := by
    rw [show D.t+x+D.u i-D.u (k+n) = D.t+D.r+D.u i-D.u k by unfold x; omega]
    exact hf
  have hb := D.short_unit hn hcn h0 h hi (show x = D.r+D.u n from rfl) ht hl hu hg
  obtain ⟨ha,hdiag,hnxt⟩ := D.run_next hn hcn h0 h rfl hb
  have hdk := D.short_start hi prev hk hf
  have hdl : n+1 ∣ k+n+1 := by rw [add_assoc]; exact dvd_add hdk (dvd_refl _)
  have hend := fun j hj => D.short_end hi prev hdiag hnxt hl hdl hg (j := j) hj
  have he := D.shift_sum hn h hi prev hd (show x = D.r+D.u n from rfl) hend
  have hni : i ≠ n := by rintro rfl; exact hd (dvd_refl _)
  have hz := D.unit_zero hb hi hn hni
  rw [show x+D.u i-D.u n = D.r+D.u i by unfold x; omega] at hz
  rw [he,hz,mul_zero,sub_zero] at hs
  exact D.shift_impossible hn hcn h hi rfl ht hb ha hdiag hs

end Letac.One
