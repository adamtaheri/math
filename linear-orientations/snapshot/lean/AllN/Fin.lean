import AllN.OwnC
import AllN.Build

/-! # The packing theorem -/

open Finset Packing HighConn

namespace AllN

variable {V : Type*} [Fintype V] [DecidableEq V]

open Tr

/-- the final computation, with `P = 4cs`, `p = cs` -/
theorem fin_arith {c s l k E κ J B Δ b : ℝ} (hc : 2 ≤ c) (hs : 2 ≤ s) (hl0 : 0 ≤ l) (hl : l ≤ s * s) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (hB : 0 ≤ B) (hΔ : 0 ≤ Δ) (hb : 0 ≤ b) (hq : 0 < κ + J) (hE : 0 ≤ E) (hk : k = (c ^ 2 - c + 2) * l + E)
    (hEs : 168 * c ^ 2 * s ^ 2 + 4 * E < 7 * E * s)
    (h1 : 4 * c * s * B ≤ 4 * c * s * κ + Δ) (h3 : Δ ≤ J + (c - 1) * B) (h4 : c * s * b ≤ κ + Δ)
    (h : 4 * c * s * k * (κ + J) ≤ 4 * c * s * (l * (2 * c * (κ + J) + (c - 1) * (c - 2) * B + c * (c - 1) * b)) + 2 * c * (l * Δ) +
      2 * (4 * c * s * (2 * (4 * c * s) * Δ + c * c * B)) + 2 * (4 * c * s * ((c - 1) * (c * s) * B)) + 2 * k * ((c - 1) * B)) : False := by
  set q := κ + J with hqd
  have hs0 : 0 < s := by linarith
  have hc0 : 0 < c := by linarith
  have hcs : 0 < c * s := mul_pos hc0 hs0
  have hcs2 : 2 * c ≤ c * s := by nlinarith
  -- deaths
  have d1 : 7 * Δ ≤ 8 * (c - 1) * q := by
    have e1 : 4 * c * s * Δ ≤ 4 * c * s * J + (c - 1) * (4 * c * s * κ + Δ) := by
      have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * c * s by nlinarith)
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c - 1 by linarith)
      nlinarith
    have e2 : 4 * c * s * J ≤ (c - 1) * (4 * c * s * J) := by
      have := mul_nonneg (show 0 ≤ c - 2 by linarith) (show 0 ≤ 4 * c * s * J by positivity)
      linarith
    have e3 : 8 * ((c - 1) * Δ) ≤ 4 * c * s * Δ := by
      have : 8 * (c - 1) ≤ 4 * c * s := by linarith
      have := mul_le_mul_of_nonneg_right this hΔ
      linarith
    have e4 : 4 * c * s * (7 * Δ) ≤ 4 * c * s * (8 * (c - 1) * q) := by
      rw [hqd]; linarith
    exact le_of_mul_le_mul_left e4 (by nlinarith)
  have d2 : 7 * Δ ≤ 8 * c * q := by nlinarith
  have d3 : 7 * (s * B) ≤ (7 * s + 2) * q := by
    have e1 : 4 * c * s * κ ≤ 4 * c * s * q := mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)
    have e2 : 4 * c * (7 * (s * B)) ≤ 4 * c * ((7 * s + 2) * q) := by linarith
    exact le_of_mul_le_mul_left e2 (by linarith)
  have d4 : 7 * B ≤ 8 * q := by
    have e2 : s * (7 * B) ≤ s * (8 * q) := by nlinarith
    exact le_of_mul_le_mul_left e2 hs0
  have d5 : 7 * (s * b) ≤ 8 * q := by
    have e2 : c * (7 * (s * b)) ≤ c * (8 * q) := by nlinarith
    exact le_of_mul_le_mul_left e2 hc0
  -- the seven terms, each multiplied by `7 s`
  have hc1 : 0 ≤ c - 1 := by linarith
  have hc2 : 0 ≤ c - 2 := by linarith
  have hsq : 0 ≤ s * q := by positivity
  have t1 : 7 * s * (l * ((c - 1) * (c - 2) * B)) ≤ 7 * s * (l * ((c - 1) * (c - 2) * q)) + 2 * c ^ 2 * s ^ 2 * q := by
    have e0 : 0 ≤ l * ((c - 1) * (c - 2)) := by positivity
    have e1 := mul_le_mul_of_nonneg_left d3 e0
    have e2 : l * ((c - 1) * (c - 2)) ≤ s * s * c ^ 2 := mul_le_mul hl (by nlinarith) (by positivity) (by positivity)
    have e3 := mul_le_mul_of_nonneg_right e2 (show 0 ≤ 2 * q by linarith)
    linarith
  have t2 : 7 * s * (l * (c * (c - 1) * b)) ≤ 8 * c ^ 2 * s ^ 2 * q := by
    have e0 : 0 ≤ l * (c * (c - 1)) := by positivity
    have e1 := mul_le_mul_of_nonneg_left d5 e0
    have e2 : l * (c * (c - 1)) ≤ s * s * c ^ 2 := mul_le_mul hl (by nlinarith) (by positivity) (by positivity)
    have e3 := mul_le_mul_of_nonneg_right e2 (show 0 ≤ 8 * q by linarith)
    linarith
  have t3 : 7 * (l * Δ) ≤ 4 * c ^ 2 * s ^ 2 * q := by
    have e1 := mul_le_mul_of_nonneg_left d2 hl0
    have e2 := mul_le_mul_of_nonneg_right hl (show 0 ≤ 8 * c * q by positivity)
    have e3 := mul_le_mul_of_nonneg_right (show 2 * c ≤ c ^ 2 by nlinarith) (show 0 ≤ 4 * (s ^ 2 * q) by positivity)
    linarith
  have t4 : 7 * (c * s * Δ) ≤ 8 * c ^ 2 * s * q := by
    have e1 := mul_le_mul_of_nonneg_left d2 hcs.le
    linarith
  have t5 : 7 * (c * c * B) ≤ 4 * c ^ 2 * s * q := by
    have e1 := mul_le_mul_of_nonneg_left d4 (show 0 ≤ c * c by positivity)
    have e2 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * c ^ 2 * q by positivity)
    linarith
  have t6 : 7 * ((c - 1) * (c * s) * B) ≤ 8 * c ^ 2 * s * q := by
    have e1 := mul_le_mul_of_nonneg_left d4 (show 0 ≤ (c - 1) * (c * s) by positivity)
    have e2 : (c - 1) * (c * s) ≤ c ^ 2 * s := by nlinarith
    have e3 := mul_le_mul_of_nonneg_right e2 (show 0 ≤ 8 * q by linarith)
    linarith
  have hk0 : 0 ≤ k := by
    rw [hk]
    have : 0 ≤ c ^ 2 - c + 2 := by nlinarith
    positivity
  have hkle : k ≤ c ^ 2 * s ^ 2 + E := by
    have e1 := mul_le_mul_of_nonneg_right (show c ^ 2 - c + 2 ≤ c ^ 2 by linarith) hl0
    have e2 := mul_le_mul_of_nonneg_left hl (show 0 ≤ c ^ 2 by positivity)
    rw [hk]; linarith
  have t7 : 7 * (k * ((c - 1) * B)) ≤ 8 * c * (c ^ 2 * s ^ 2 + E) * q := by
    have e1 := mul_le_mul_of_nonneg_left d4 (show 0 ≤ k * (c - 1) by positivity)
    have e2 : k * (c - 1) ≤ (c ^ 2 * s ^ 2 + E) * c := mul_le_mul hkle (by linarith) hc1 (by positivity)
    have e3 := mul_le_mul_of_nonneg_right e2 (show 0 ≤ 8 * q by linarith)
    linarith
  -- combine
  have f1 : 4 * c * (7 * s * (k * q)) ≤ 4 * c * (7 * s * (l * ((c ^ 2 - c + 2) * q)) + (168 * c ^ 2 * s ^ 2 + 4 * E) * q) := by
    have g1 := mul_le_mul_of_nonneg_left t1 (show 0 ≤ 4 * c by linarith)
    have g2 := mul_le_mul_of_nonneg_left t2 (show 0 ≤ 4 * c by linarith)
    have g3 := mul_le_mul_of_nonneg_left t3 (show 0 ≤ 2 * c by linarith)
    have g4 := mul_le_mul_of_nonneg_left t4 (show 0 ≤ 64 * c * s by positivity)
    have g5 := mul_le_mul_of_nonneg_left t5 (show 0 ≤ 8 * c * s by positivity)
    have g6 := mul_le_mul_of_nonneg_left t6 (show 0 ≤ 8 * c * s by positivity)
    have g7 := t7
    linarith
  have f2 := le_of_mul_le_mul_left f1 (show 0 < 4 * c by linarith)
  have f3 : 7 * s * (k * q) = 7 * s * (l * ((c ^ 2 - c + 2) * q)) + 7 * E * s * q := by rw [hk]; ring
  rw [f3] at f2
  have f4 : 7 * E * s * q ≤ (168 * c ^ 2 * s ^ 2 + 4 * E) * q := by linarith
  have := le_of_mul_le_mul_right f4 hq
  linarith

/-- the theorem for connectivity `(c^2-c+2) l + E`, with a condition on `E` and an integer `s ≥ √l` -/
theorem packing_aux (G : SimpleGraph V) {c l k s : ℕ} {E : ℝ} (hc : 2 ≤ c) (hl : 1 ≤ l) (hs : 2 ≤ s) (hls : l ≤ s * s)
    (hk : (k : ℝ) = ((c : ℝ) ^ 2 - c + 2) * l + E) (hE : 0 ≤ E) (hEs : 168 * (c : ℝ) ^ 2 * s ^ 2 + 4 * E < 7 * E * s)
    (hPk : 4 * c * s ≤ k) (hG : IsKConnected G k) :
    ∃ H : Fin l → SimpleGraph V, (∀ i, H i ≤ G ∧ IsKConnected (H i) c) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j) := by
  classical
  have hcP : 8 * c ≤ 4 * c * s := by nlinarith
  obtain ⟨χ, R, hR, hX, hF, hz⟩ := exists_tree (V := V) (c := c) (P := 4 * c * s) (by omega : 0 < l) (by omega)
    (hPk.trans_lt hG.1) G
  by_cases hleaf : ∃ n, R = leaf n
  · obtain ⟨n, rfl⟩ := hleaf
    refine ⟨fun i => col G χ i, fun i => ⟨fun u v h => h.1, ?_⟩, fun i j hij => ?_⟩
    · have := hR.loc.cc i i.2 trivial
      rw [hX, hF] at this
      exact (cc_univ_iff (by omega) _).1 this
    · rw [SimpleGraph.disjoint_left]
      intro u v h h'
      exact hij (Fin.ext (h.2.symm.trans h'.2))
  · exfalso
    push Not at hleaf
    set J : Finset V := univ.filter fun v => lv v R = 0 with hJd
    have hJ : ∀ v, v ∈ J ↔ lv v R = 0 := fun v => by rw [hJd, mem_filter]; simp
    have hU := upper hc (by omega) hR hz hF hJ (c * s)
    have hL := lower (by omega) (by omega) hPk hR hX hleaf hG hJ (c * s)
    have n1 := num_count R
    have n2 := num_z0 hR
    have n3 := num_total hR
    have n4 := num_bb (by omega) hR
    have n5 := (num_bg (c * s) R).1
    have n6 := num_J (J := J) (t := R) fun v hv => by rw [hJ] at hv; omega
    rw [hX, card_univ] at n3
    have hV : 0 < Fintype.card V := lt_of_le_of_lt (Nat.zero_le _) hG.1
    have hq : 0 < ka R + J.card := by
      by_contra h0
      have h1 : J = ∅ := card_eq_zero.1 (by omega)
      obtain ⟨v⟩ := Fintype.card_pos_iff.1 hV
      have h2 : v ∉ J := by rw [h1]; exact notMem_empty v
      rw [hJ] at h2
      obtain ⟨L, hL', -⟩ := num_lv_pos.1 (Nat.one_le_iff_ne_zero.2 h2)
      have h3 := num_lf_card (by omega) hR
      have := card_pos.2 ⟨L, hL'⟩
      omega
    have m1 : 4 * c * s * nb R ≤ 4 * c * s * ka R + dl R := by
      have := Nat.mul_le_mul_left (4 * c * s) (show nb R ≤ ka R + z0 R by omega)
      rw [mul_add] at this
      omega
    have m3 : dl R ≤ J.card + (c - 1) * nb R := by omega
    have m := Nat.add_le_add_right (Nat.add_le_add_right hU (2 * k * ((c - 1) * nb R))) (4 * c * s * ((c - 1) * (c * s) * nb R))
    have m := hL.trans m
    have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
    have hc1 : ((c - 1 : ℕ) : ℝ) = c - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hc2 : ((c - 2 : ℕ) : ℝ) = c - 2 := by rw [Nat.cast_sub (by omega)]; simp
    refine fin_arith (c := c) (s := s) (l := l) (k := k) (E := E) (κ := ka R) (J := J.card) (B := nb R) (Δ := dl R) (b := bg (c * s) R)
      hcR (by exact_mod_cast hs) (by positivity) (by exact_mod_cast hls) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by exact_mod_cast hq) hE hk hEs (by exact_mod_cast m1) ?_ ?_ ?_
    · have := (Nat.cast_le (α := ℝ)).2 m3
      push_cast at this
      rw [hc1] at this
      exact this
    · have n5 : c * s * bg (c * s) R ≤ ka R + dl R := n5
      exact_mod_cast n5
    · have := (Nat.cast_le (α := ℝ)).2 m
      push_cast at this
      rw [hc1, hc2] at this
      linarith

/-- **Theorem L1.** Let `c ≥ 2`. If `k ≥ (c² - c + 2) l + 24 c² √l + 54 c²`, then every `k`-connected graph has `l` edge-disjoint
`c`-connected spanning subgraphs. The number of vertices is arbitrary. -/
theorem packing_linear (G : SimpleGraph V) {c l k : ℕ} (hc : 2 ≤ c)
    (hk : ((c : ℝ) ^ 2 - c + 2) * l + 24 * c ^ 2 * √l + 54 * c ^ 2 ≤ k) (hG : IsKConnected G k) :
    ∃ H : Fin l → SimpleGraph V, (∀ i, H i ≤ G ∧ IsKConnected (H i) c) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j) := by
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hr0 : 0 ≤ √(l : ℝ) := Real.sqrt_nonneg _
  have hr2 : √(l : ℝ) * √(l : ℝ) = l := Real.mul_self_sqrt hl0
  have hcc : (4 : ℝ) ≤ c ^ 2 := by nlinarith
  have hccr : 0 ≤ (c : ℝ) ^ 2 * √l := by positivity
  rcases Nat.lt_or_ge l 2 with hl | hl
  · -- `l ≤ 1`
    refine ⟨fun _ => G, fun i => ⟨le_rfl, hG.mono ?_⟩, fun i j hij => absurd (Fin.ext (by omega)) hij⟩
    have h1 : 0 ≤ ((c : ℝ) ^ 2 - c + 2) * l := mul_nonneg (by nlinarith) hl0
    have h2 : (c : ℝ) ≤ k := by nlinarith
    exact_mod_cast h2
  · set x : ℝ := ((c : ℝ) ^ 2 - c + 2) * l + 24 * c ^ 2 * √l + 54 * c ^ 2 with hx
    have hx0 : 0 ≤ x := by
      have h1 : 0 ≤ ((c : ℝ) ^ 2 - c + 2) * l := mul_nonneg (by nlinarith) hl0
      positivity
    set s := ⌈√(l : ℝ)⌉₊ with hsd
    have hs1 : √(l : ℝ) ≤ s := Nat.le_ceil _
    have hs2 : (s : ℝ) < √l + 1 := Nat.ceil_lt_add_one hr0
    have hs : 2 ≤ s := by
      rw [hsd]
      refine Nat.succ_le_of_lt (Nat.lt_ceil.2 ?_)
      rw [Nat.cast_one, Real.lt_sqrt (by norm_num)]
      have : (2 : ℝ) ≤ l := by exact_mod_cast hl
      linarith
    have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
    have hls : l ≤ s * s := by
      have : (l : ℝ) ≤ s * s := by rw [← hr2]; exact mul_le_mul hs1 hs1 hr0 (by linarith)
      exact_mod_cast this
    have hk0 : ⌈x⌉₊ ≤ k := Nat.ceil_le.2 hk
    have y1 : x ≤ ⌈x⌉₊ := Nat.le_ceil _
    have y2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
    set k₀ := ⌈x⌉₊
    have hE1 : 24 * (c : ℝ) ^ 2 * √l + 54 * c ^ 2 ≤ k₀ - ((c : ℝ) ^ 2 - c + 2) * l := by linarith
    have hE2 : k₀ - ((c : ℝ) ^ 2 - c + 2) * l < 24 * (c : ℝ) ^ 2 * √l + 54 * c ^ 2 + 1 := by linarith
    refine packing_aux G (k := k₀) (s := s) (E := k₀ - ((c : ℝ) ^ 2 - c + 2) * l) hc (by omega) hs hls (by ring) ?_ ?_ ?_
      (hG.mono hk0)
    · refine le_trans ?_ hE1; positivity
    · set E := (k₀ : ℝ) - ((c : ℝ) ^ 2 - c + 2) * l
      have z1 : 24 * (c : ℝ) ^ 2 * s + 30 * c ^ 2 ≤ E := by nlinarith
      have z2 : E ≤ 24 * (c : ℝ) ^ 2 * s + 55 * c ^ 2 := by nlinarith
      have z3 := mul_le_mul_of_nonneg_right z1 (show (0 : ℝ) ≤ 7 * s by linarith)
      have z4 := mul_le_mul_of_nonneg_left hsR (show (0 : ℝ) ≤ c ^ 2 by positivity)
      nlinarith
    · have h1 : (4 * c * s : ℝ) ≤ k₀ := by
        have h2 : 0 ≤ ((c : ℝ) ^ 2 - c + 2) * l := mul_nonneg (by nlinarith) hl0
        have h3 : (4 * c * s : ℝ) ≤ 2 * c ^ 2 * (√l + 1) := by
          have := mul_le_mul (show (4 * c : ℝ) ≤ 2 * c ^ 2 by nlinarith) hs2.le (by linarith) (by positivity)
          linarith
        nlinarith
      exact_mod_cast h1

/-- Theorem L1 with the constants of the paper proof. -/
theorem packing_linear' (G : SimpleGraph V) {c l k : ℕ} (hc : 2 ≤ c)
    (hk : ((c : ℝ) ^ 2 - c + 2) * l + 30 * c ^ 2 * √l + 156 * c ^ 2 + 1 ≤ k) (hG : IsKConnected G k) :
    ∃ H : Fin l → SimpleGraph V, (∀ i, H i ≤ G ∧ IsKConnected (H i) c) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j) := by
  refine packing_linear G hc ?_ hG
  have h1 : 0 ≤ (c : ℝ) ^ 2 * √l := by positivity
  have h2 : 0 ≤ (c : ℝ) ^ 2 := by positivity
  linarith

/-- Variant with `⌈√l⌉`, better for small `l`. -/
theorem packing_ceil (G : SimpleGraph V) {c l k : ℕ} (hc : 2 ≤ c) (hl : 2 ≤ l)
    (hk : ((c : ℝ) ^ 2 - c + 2) * l + 34 * c ^ 2 * ⌈√(l : ℝ)⌉₊ ≤ k) (hG : IsKConnected G k) :
    ∃ H : Fin l → SimpleGraph V, (∀ i, H i ≤ G ∧ IsKConnected (H i) c) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j) := by
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hr0 : 0 ≤ √(l : ℝ) := Real.sqrt_nonneg _
  have hs1 : √(l : ℝ) ≤ ⌈√(l : ℝ)⌉₊ := Nat.le_ceil _
  have hs : 2 ≤ ⌈√(l : ℝ)⌉₊ := by
    refine Nat.succ_le_of_lt (Nat.lt_ceil.2 ?_)
    rw [Nat.cast_one, Real.lt_sqrt (by norm_num)]
    have : (2 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  set s := ⌈√(l : ℝ)⌉₊
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hls : l ≤ s * s := by
    have : (l : ℝ) ≤ s * s := by rw [← Real.mul_self_sqrt hl0]; exact mul_le_mul hs1 hs1 hr0 (by linarith)
    exact_mod_cast this
  have hcc : c ≤ c ^ 2 := by nlinarith
  have e : (((c ^ 2 - c + 2) * l + 34 * c ^ 2 * s : ℕ) : ℝ) = ((c : ℝ) ^ 2 - c + 2) * l + 34 * c ^ 2 * s := by
    push_cast [Nat.cast_sub hcc]; ring
  have hE : 0 < (c : ℝ) ^ 2 * s := by positivity
  refine packing_aux G (k := (c ^ 2 - c + 2) * l + 34 * c ^ 2 * s) (s := s) (E := 34 * c ^ 2 * s) hc (by omega) hs hls e (by positivity)
    ?_ ?_ (hG.mono (by rw [← e] at hk; exact_mod_cast hk))
  · nlinarith [mul_le_mul_of_nonneg_left hsR hE.le]
  · have : 4 * c * s ≤ 34 * c ^ 2 * s := Nat.mul_le_mul_right s (by nlinarith)
    omega

end AllN
