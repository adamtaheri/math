import HighConn.Count

/-! # The packing theorem for c-connected spanning subgraphs -/

open Finset Packing

namespace HighConn

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Geometric growth up to `s`: a lower bound for the last term and an upper bound for the sum. -/
theorem main_geom {q : ℕ → ℕ} {L : ℝ} (hL : 1 < L) (h0 : 2 ≤ q 0) (s : ℕ) (h : ∀ t < s, L * q t ≤ q (t + 1)) :
    2 * L ^ s ≤ q s ∧ ∑ a ∈ range (s + 1), (q a : ℝ) ≤ q s * (L / (L - 1)) := by
  have hL1 : 0 < L - 1 := by linarith
  induction s with
  | zero =>
    have h0' : (2 : ℝ) ≤ q 0 := by exact_mod_cast h0
    refine ⟨by simpa using h0', ?_⟩
    rw [zero_add, sum_range_one]
    exact le_mul_of_one_le_right (by positivity) ((one_le_div hL1).2 (by linarith))
  | succ s ih =>
    obtain ⟨h1, h2⟩ := ih fun t ht => h t (by omega)
    have h3 := h s (by omega)
    constructor
    · rw [pow_succ]
      nlinarith
    · rw [sum_range_succ]
      have h4 : (q s : ℝ) * (L / (L - 1)) ≤ q (s + 1) / (L - 1) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) hL1.le
      have h5 : (q (s + 1) : ℝ) * (L / (L - 1)) = q (s + 1) / (L - 1) + q (s + 1) := by
        field_simp
        ring
      linarith

/-- A sequence with values in `[2, n]` cannot grow by the factor `L` in each of the first `N` steps, if `2 L ^ N > n`. -/
theorem main_first {q : ℕ → ℕ} {L : ℝ} (hL : 1 < L) (h0 : 2 ≤ q 0) {N : ℕ} (hN : (q N : ℝ) < 2 * L ^ N) :
    ∃ s < N, (q (s + 1) : ℝ) < L * q s ∧ ∀ t < s, L * q t ≤ q (t + 1) := by
  classical
  have hex : ∃ s, s < N ∧ (q (s + 1) : ℝ) < L * q s := by
    by_contra hc
    push Not at hc
    exact absurd (main_geom hL h0 N hc).1 (not_le.2 hN)
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun t ht => ?_⟩
  have := Nat.find_min hex ht
  by_contra hc
  exact this ⟨ht.trans (Nat.find_spec hex).1, not_le.1 hc⟩

/-- In a best system over a `k`-connected graph with `k` large enough, `R_0` is `c`-connected. -/
theorem main_univ_mem {G : SimpleGraph V} {c M m k : ℕ} {L : ℝ} (hc : 2 ≤ c) (hm : 1 ≤ m) (hM : 2 * c ≤ M) (hMk : M ≤ k)
    (hL : 1 < L)
    (hk : 2 * c * L * ((m : ℝ) + Real.logb L (Fintype.card V / 2)) + 2 * ((c : ℝ) - 1) * (M + c) * (L / (L - 1)) ≤
      (1 - 2 * ((c : ℝ) - 1) / M) * k)
    (hG : IsKConnected G k) {N : ℕ} (hN : Real.logb L (Fintype.card V / 2) < N) {χ : Sym2 V → Fin (m + N + 1)}
    (h : BestSys c M m N G χ) : univ ∈ members c M (col G χ (m + 0)) := by
  by_contra hu0
  have hV : 2 ≤ Fintype.card V := by have := hG.1; omega
  have hu : ∀ s ≤ N, univ ∉ members c M (col G χ (m + s)) := by
    intro s hs hmem
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · exact hu0 hmem
    · obtain ⟨U, hU, hsub⟩ := h.member_subset hs0 hs hmem
      rw [univ_subset_iff.1 hsub] at hU
      exact hu0 hU
  have hn : (0 : ℝ) < Fintype.card V / 2 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
    linarith
  have hL0 : 0 < L := by linarith
  have hL1 : 0 < L - 1 := by linarith
  set q' : ℕ → ℕ := fun s => q c M (col G χ (m + s)) with hq'
  have hq2 : ∀ s ≤ N, 2 ≤ q' s := fun s hs => two_le_q hV (hu s hs)
  have hqn : ∀ s, q' s ≤ Fintype.card V := fun s => q_le_card (by omega) hM _
  obtain ⟨s, hsN, hs1, hs2⟩ := main_first (q := q') hL (hq2 0 (by omega)) (N := N) (by
    have h1 : (Fintype.card V : ℝ) / 2 < L ^ (N : ℝ) := (Real.logb_lt_iff_lt_rpow hL hn).1 hN
    rw [Real.rpow_natCast] at h1
    have h2 : (q' N : ℝ) ≤ Fintype.card V := by exact_mod_cast hqn N
    linarith)
  obtain ⟨hg1, hg2⟩ := main_geom hL (hq2 0 (by omega)) s hs2
  have hslog : (s : ℝ) ≤ Real.logb L (Fintype.card V / 2) := by
    rw [Real.le_logb_iff_rpow_le hL hn, Real.rpow_natCast]
    have h2 : (q' s : ℝ) ≤ Fintype.card V := by exact_mod_cast hqn s
    linarith
  have hup := h.upper hc hM (s := s) (by omega)
  have hlo := lower (by omega) hM hMk hG (col G χ (m + s)) (hu s (by omega))
  set E := (Eo G (members c M (col G χ (m + s)))).card
  change E ≤ 2 * (c * (m + s) * q' (s + 1)) + 2 * ((c - 1) * (M + c) * ∑ a ∈ range (s + 1), q' a) at hup
  change M * (k * q' s) ≤ M * E + k * (2 * (c - 1) * q' s) at hlo
  have hup' : (E : ℝ) ≤ 2 * (c * (m + s) * q' (s + 1)) + 2 * (((c : ℝ) - 1) * (M + c) * ∑ a ∈ range (s + 1), (q' a : ℝ)) := by
    have := (Nat.cast_le (α := ℝ)).2 hup
    push_cast [Nat.cast_sub (by omega : 1 ≤ c)] at this
    exact this
  have hlo' : (M : ℝ) * (k * q' s) ≤ M * E + k * (2 * ((c : ℝ) - 1) * q' s) := by
    have := (Nat.cast_le (α := ℝ)).2 hlo
    push_cast [Nat.cast_sub (by omega : 1 ≤ c)] at this
    exact this
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hc2 : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hq0 : (0 : ℝ) < q' s := by
    have := hq2 s (by omega)
    exact_mod_cast (by omega : 0 < q' s)
  have h1 : (1 - 2 * ((c : ℝ) - 1) / M) * k * q' s ≤ E := by
    have : (1 - 2 * ((c : ℝ) - 1) / M) * k * q' s = (M * (k * q' s) - k * (2 * ((c : ℝ) - 1) * q' s)) / M := by
      field_simp
    rw [this, div_le_iff₀ hM0]
    linarith
  have h2 : 2 * ((c : ℝ) * (m + s) * q' (s + 1)) < 2 * (c * (m + s) * (L * q' s)) := by
    have : (0 : ℝ) < c * (m + s) := by positivity
    have := mul_lt_mul_of_pos_left hs1 this
    linarith
  have h3 : 2 * (((c : ℝ) - 1) * (M + c) * ∑ a ∈ range (s + 1), (q' a : ℝ)) ≤
      2 * (((c : ℝ) - 1) * (M + c) * (q' s * (L / (L - 1)))) := by
    have : (0 : ℝ) ≤ ((c : ℝ) - 1) * (M + c) := mul_nonneg (by linarith) (by positivity)
    have := mul_le_mul_of_nonneg_left hg2 this
    linarith
  have h4 := mul_le_mul_of_nonneg_right hk hq0.le
  have h5 : 2 * (c : ℝ) * L * (m + s) * q' s ≤ 2 * c * L * (m + Real.logb L (Fintype.card V / 2)) * q' s := by
    have : (0 : ℝ) ≤ 2 * c * L := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) this) hq0.le
  nlinarith

/-- **Theorem.** Let `c ≥ 2`, `M ≥ 2c`, `L > 1`, and let `G` be `k`-connected on `n` vertices, `k ≥ M`, with
`(1 - 2(c-1)/M) k ≥ 2 c L (l - 1 + log_L (n/2)) + 2 (c-1) (M+c) L/(L-1)`. Then `G` has `l` edge-disjoint `c`-connected spanning subgraphs. -/
theorem packing_highConn (G : SimpleGraph V) {c l k M : ℕ} {L : ℝ} (hc : 2 ≤ c) (hl : 1 ≤ l) (hM : 2 * c ≤ M) (hMk : M ≤ k) (hL : 1 < L)
    (hk : 2 * c * L * ((l : ℝ) - 1 + Real.logb L (Fintype.card V / 2)) + 2 * ((c : ℝ) - 1) * (M + c) * (L / (L - 1)) ≤
      (1 - 2 * ((c : ℝ) - 1) / M) * k)
    (hG : IsKConnected G k) :
    ∃ H : Fin l → SimpleGraph V, (∀ i, H i ≤ G ∧ IsKConnected (H i) c) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j) := by
  induction l, hl using Nat.le_induction with
  | base => exact ⟨fun _ => G, fun _ => ⟨le_rfl, hG.mono (by omega)⟩, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  | succ m hm ih =>
    push_cast at hk
    rw [add_sub_cancel_right] at hk
    obtain ⟨H, hH, hd⟩ := ih (by
      refine le_trans ?_ hk
      have : (0 : ℝ) ≤ 2 * c * L := mul_nonneg (by positivity) (by linarith)
      have := mul_le_mul_of_nonneg_left (by linarith : (m : ℝ) - 1 + Real.logb L (Fintype.card V / 2) ≤
        m + Real.logb L (Fintype.card V / 2)) this
      linarith)
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.logb L (Fintype.card V / 2))
    obtain ⟨χ, hχ⟩ := exists_bestSys (M := M) (exists_goodSys (N := N) (by omega) H hH hd)
    have hu := main_univ_mem hc hm hM hMk hL hk hG hN hχ
    refine ⟨fun i => col G χ i, fun i => ⟨fun u v h => h.1, ?_⟩, fun i j hij => ?_⟩
    · rw [← cc_univ_iff (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 i.2 with h | h
      · exact hχ.1 i h
      · change CC c (col G χ (i : ℕ)) univ
        rw [h]
        exact (mem_members.1 hu).2.1
    · rw [disjoint_iff_inf_le]
      rintro u v ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      exact hij (Fin.ext (h1.symm.trans h2))

/-- **Corollary.** For `0 < ε ≤ 1`, connectivity `(2+ε) c l + (27/ε) c log n + 400 c²/ε²` suffices. -/
theorem packing_highConn_eps (G : SimpleGraph V) {c l k : ℕ} {ε : ℝ} (hc : 2 ≤ c) (hl : 1 ≤ l) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hk : (2 + ε) * c * l + 27 / ε * c * Real.log (Fintype.card V) + 400 * c ^ 2 / ε ^ 2 ≤ (k : ℝ))
    (hG : IsKConnected G k) :
    ∃ H : Fin l → SimpleGraph V, (∀ i, H i ≤ G ∧ IsKConnected (H i) c) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j) := by
  have hc2 : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set M : ℕ := ⌈16 * ((c : ℝ) - 1) / ε⌉₊ + 2 * c with hMdef
  have hMlo : 16 * ((c : ℝ) - 1) / ε + 2 * c ≤ M := by
    rw [hMdef]; push_cast
    linarith [Nat.le_ceil (16 * ((c : ℝ) - 1) / ε)]
  have hMhi : (M : ℝ) ≤ 16 * ((c : ℝ) - 1) / ε + 1 + 2 * c := by
    rw [hMdef]; push_cast
    linarith [Nat.ceil_lt_add_one (a := 16 * ((c : ℝ) - 1) / ε) (div_nonneg (by linarith) hε.le)]
  have hMc : ((M : ℝ) + c) ≤ 19 * c / ε := by
    refine (add_le_add_left hMhi _).trans ?_
    have h1 : 1 + 3 * (c : ℝ) ≤ (1 + 3 * c) / ε := by
      rw [le_div_iff₀ hε]; nlinarith
    have h2 : 16 * ((c : ℝ) - 1) / ε + (1 + 3 * c) / ε ≤ 19 * c / ε := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hε.le
    linarith
  have hn2 : 2 ≤ n := by
    have hk0 : (2 : ℝ) ≤ k := by
      refine le_trans ?_ hk
      have h1 : 0 ≤ Real.log n := Real.log_natCast_nonneg _
      have h2 : (0 : ℝ) ≤ 27 / ε * c * Real.log n := by positivity
      have h3 : (0 : ℝ) ≤ 400 * c ^ 2 / ε ^ 2 := by positivity
      have h4 : (2 : ℝ) * 1 ≤ c * l := mul_le_mul hc2 hl1 (by norm_num) (by linarith)
      have h5 : 0 ≤ (1 + ε) * ((c : ℝ) * l) := by positivity
      linarith
    have : (k : ℝ) < n := by rw [hn]; exact_mod_cast hG.1
    linarith
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hT : (0 : ℝ) ≤ 27 / ε * c * Real.log n := by positivity
  have hMk : M ≤ k := by
    have h1 : (0 : ℝ) ≤ (2 + ε) * c * l := by positivity
    have h2 : 19 * (c : ℝ) / ε ≤ 400 * c ^ 2 / ε ^ 2 := by
      rw [div_le_div_iff₀ hε (by positivity)]
      have : 0 ≤ (c : ℝ) * ε * (400 * c - 19 * ε) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    have : (M : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hM0 : (0 : ℝ) < M := by
    have : 0 ≤ 16 * ((c : ℝ) - 1) / ε := div_nonneg (by linarith) hε.le
    linarith
  refine packing_highConn G (M := M) (L := 1 + ε / 8) hc hl (by omega) hMk (by linarith) ?_ hG
  -- the factor of `k`
  have hfac : 1 - ε / 8 ≤ 1 - 2 * ((c : ℝ) - 1) / M := by
    have : 2 * ((c : ℝ) - 1) / M ≤ ε / 8 := by
      rw [div_le_iff₀ hM0]
      have h1 := mul_le_mul_of_nonneg_left hMlo hε.le
      have h2 : ε * (16 * ((c : ℝ) - 1) / ε + 2 * c) = 16 * (c - 1) + 2 * c * ε := by field_simp
      nlinarith
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg k))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hk (by linarith))
  -- the logarithm
  have hlogL : ε / (8 + ε) ≤ Real.log (1 + ε / 8) := by
    have := Real.one_sub_inv_le_log_of_pos (x := 1 + ε / 8) (by linarith)
    have h2 : 1 - (1 + ε / 8)⁻¹ = ε / (8 + ε) := by field_simp; ring
    linarith
  have hlog : Real.logb (1 + ε / 8) (n / 2) ≤ (8 + ε) / ε * Real.log n := by
    rw [Real.logb, div_le_iff₀ (lt_of_lt_of_le (by positivity) hlogL)]
    have h1 : Real.log (n / 2) ≤ Real.log n := Real.log_le_log (by linarith) (by linarith)
    have h2 : (8 + ε) / ε * Real.log n * (ε / (8 + ε)) = Real.log n := by field_simp
    have h3 := mul_le_mul_of_nonneg_left hlogL (by positivity : 0 ≤ (8 + ε) / ε * Real.log n)
    linarith
  -- the three parts
  have p1 : 2 * (c : ℝ) * (1 + ε / 8) * (l - 1) ≤ (1 - ε / 8) * ((2 + ε) * c * l) := by
    have h0 : (0 : ℝ) ≤ c * l := by positivity
    have h1 : 0 ≤ (c : ℝ) * l * (ε / 2 - ε ^ 2 / 8) := mul_nonneg h0 (by nlinarith)
    have h2 : 0 ≤ 2 * (c : ℝ) * (1 + ε / 8) := by positivity
    nlinarith
  have p2 : 2 * (c : ℝ) * (1 + ε / 8) * Real.logb (1 + ε / 8) (n / 2) ≤ (1 - ε / 8) * (27 / ε * c * Real.log n) := by
    refine (mul_le_mul_of_nonneg_left hlog (by positivity)).trans ?_
    have h1 : 2 * (c : ℝ) * (1 + ε / 8) * ((8 + ε) / ε * Real.log n) = (2 * (1 + ε / 8) * (8 + ε)) * (c * Real.log n / ε) := by
      field_simp
    have h2 : (1 - ε / 8) * (27 / ε * c * Real.log n) = (27 * (1 - ε / 8)) * (c * Real.log n / ε) := by
      field_simp
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have p3 : 2 * ((c : ℝ) - 1) * (M + c) * ((1 + ε / 8) / (1 + ε / 8 - 1)) ≤ (1 - ε / 8) * (400 * c ^ 2 / ε ^ 2) := by
    have h1 : (1 + ε / 8) / (1 + ε / 8 - 1) ≤ 9 / ε := by
      have : (1 + ε / 8) / (1 + ε / 8 - 1) = (8 + ε) / ε := by
        rw [add_sub_cancel_left]; field_simp
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) hε.le
    have h2 : 2 * ((c : ℝ) - 1) * (M + c) ≤ 2 * c * (19 * c / ε) :=
      mul_le_mul (by linarith) hMc (by positivity) (by positivity)
    have h3 : 0 ≤ (1 + ε / 8) / (1 + ε / 8 - 1) := by
      rw [add_sub_cancel_left]; positivity
    refine (mul_le_mul h2 h1 h3 (by positivity)).trans ?_
    have h4 : 2 * (c : ℝ) * (19 * c / ε) * (9 / ε) = 342 * (c ^ 2 / ε ^ 2) := by
      field_simp; norm_num
    have h5 : (1 - ε / 8) * (400 * (c : ℝ) ^ 2 / ε ^ 2) = (400 * (1 - ε / 8)) * (c ^ 2 / ε ^ 2) := by
      field_simp
    rw [h4, h5]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- **Corollary** (`ε = 1`). Connectivity `3 c l + 27 c log n + 400 c²` suffices. -/
theorem packing_highConn_one (G : SimpleGraph V) {c l k : ℕ} (hc : 2 ≤ c) (hl : 1 ≤ l)
    (hk : 3 * c * l + 27 * c * Real.log (Fintype.card V) + 400 * c ^ 2 ≤ (k : ℝ)) (hG : IsKConnected G k) :
    ∃ H : Fin l → SimpleGraph V, (∀ i, H i ≤ G ∧ IsKConnected (H i) c) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j) :=
  packing_highConn_eps G (ε := 1) hc hl one_pos le_rfl (by norm_num; linarith) hG

/-- **Corollary.** Connectivity `3 c (l + 5 log n + 52 c)` suffices (`M = 12 c`, `L = 5/4` in the theorem). -/
theorem packing_highConn_three (G : SimpleGraph V) {c l k : ℕ} (hc : 2 ≤ c) (hl : 1 ≤ l)
    (hk : 3 * c * (l + 5 * Real.log (Fintype.card V) + 52 * c) ≤ (k : ℝ)) (hG : IsKConnected G k) :
    ∃ H : Fin l → SimpleGraph V, (∀ i, H i ≤ G ∧ IsKConnected (H i) c) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j) := by
  have hc2 : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlogn : 0 ≤ Real.log (Fintype.card V) := Real.log_natCast_nonneg _
  have hMk : 12 * c ≤ k := by
    have h1 : 3 * (c : ℝ) * 4 ≤ 3 * c * (l + 5 * Real.log (Fintype.card V) + 52 * c) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : ((12 * c : ℕ) : ℝ) ≤ k := by push_cast; linarith
    exact_mod_cast this
  have hn2 : (2 : ℝ) ≤ Fintype.card V := by
    have := hG.1
    exact_mod_cast (by omega : 2 ≤ Fintype.card V)
  refine packing_highConn G (M := 12 * c) (L := 5 / 4) hc hl (by omega) hMk (by norm_num) ?_ hG
  have hfac : (5 / 6 : ℝ) ≤ 1 - 2 * ((c : ℝ) - 1) / ((12 * c : ℕ) : ℝ) := by
    have : 2 * ((c : ℝ) - 1) / ((12 * c : ℕ) : ℝ) ≤ 1 / 6 := by
      rw [div_le_iff₀ (by push_cast; positivity)]
      push_cast
      linarith
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg k))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hk (by norm_num))
  have hlogL : (1 / 5 : ℝ) ≤ Real.log (5 / 4) := by
    have := Real.one_sub_inv_le_log_of_pos (x := 5 / 4) (by norm_num)
    norm_num at this ⊢
    exact this
  have hlog : Real.logb (5 / 4) (Fintype.card V / 2) ≤ 5 * Real.log (Fintype.card V) := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    have h1 : Real.log (Fintype.card V / 2) ≤ Real.log (Fintype.card V) := Real.log_le_log (by linarith) (by linarith)
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ c)
  push_cast
  norm_num
  nlinarith

end HighConn

