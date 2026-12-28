import Packing.Count
import Packing.Lower

/-! # The packing theorem -/

open Finset

namespace Packing

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem main_rho_univ (T : Hier V) (N : ℕ) : T.rho N univ = (T.P N).card + (T.I N).card := by
  have h : inside (T.P N) univ = T.P N := by
    unfold inside
    exact filter_true_of_mem fun D _ => subset_univ D
  unfold Hier.rho pieces Hier.I
  rw [h]

theorem main_univ_not_mem {H : ℕ → SimpleGraph V} {l : ℕ} (h : ∃ j < l, ¬ Good (H j) univ) : univ ∉ fam H l 1 := by
  classical
  obtain ⟨j, hj, hjn⟩ := h
  have hlt : cls H l (fam H l 0) < l := by
    by_contra hc
    exact hjn (good_of_lt_cls (l := l) (P := fam H l 0) (by omega) (by simp [fam]))
  obtain ⟨X, hX, hXn⟩ := not_good_cls hlt
  have hXu : X = univ := by simpa [fam] using hX
  subst hXu
  intro hu
  have hf : fam H l 1 = step H l (fam H l 0) := rfl
  rw [hf, step, ite_eq_left hlt, mem_biUnion] at hu
  obtain ⟨Y, _, hY⟩ := hu
  exact hXn (mem_blocks.1 hY).2.1

/-- Summing the bounds `r * #{s ∈ S : r < f s} ≤ q` over the thresholds `r < p`. -/
theorem main_sum {ι : Type*} (S : Finset ι) (f : ι → ℕ) {p q : ℕ} (hp : 1 ≤ p) (hf : ∀ s ∈ S, f s ≤ p)
    (hq : ∀ r, r * (S.filter fun s => r < f s).card ≤ q) :
    ((∑ s ∈ S, f s : ℕ) : ℚ) ≤ S.card + q * harmonic (p - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  have h1 : ∑ s ∈ S, f s = ∑ r ∈ range (n + 1), (S.filter fun s => r < f s).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun s hs => ?_
    rw [← card_filter]
    have : (range (n + 1)).filter (fun r => r < f s) = range (f s) := by
      ext r
      have := hf s hs
      simp only [mem_filter, mem_range]
      omega
    rw [this, card_range]
  rw [h1, sum_range_succ', Nat.cast_add, add_comm]
  refine add_le_add (by exact_mod_cast card_filter_le _ _) ?_
  rw [Nat.add_sub_cancel, harmonic, mul_sum, Nat.cast_sum]
  refine sum_le_sum fun r _ => ?_
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact_mod_cast hq (r + 1)

theorem main_arith {k l p q κ i s b t0 e z : ℕ} {h : ℚ} (hl : 2 ≤ l) (hp : 1 ≤ p) (h0 : 0 ≤ h)
    (hk : 4 * l + 2 * l / p + 3 * h + 7 + 3 * (k - 4 * l - 1) / (2 * l) ≤ (k : ℚ))
    (hq : q = κ + i) (h1 : s + b + i + t0 + 2 ≤ 2 * q) (h2 : p * b ≤ q) (hz : (z : ℚ) ≤ s + q * h)
    (hU : e + 2 * s ≤ 4 * l * q + 2 * l * b + 2 * z)
    (hL : 2 * l * (k * q) ≤ 2 * l * (e + 2 * κ + t0 + z) + (k - (2 * l + 1)) * (κ + t0)) : False := by
  have hl' : (2 : ℚ) ≤ l := by exact_mod_cast hl
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hl0 : (0 : ℚ) < 2 * l := by linarith
  -- `c` is the relative loss of the chunks inside `R`
  set c : ℚ := (k - (2 * l + 1)) / (2 * l) with hc
  have hc1 : c * (2 * l) = k - (2 * l + 1) := div_mul_cancel₀ _ hl0.ne'
  have hc2 : 3 * ((k : ℚ) - 4 * l - 1) / (2 * l) = 3 * c - 3 := by
    rw [div_eq_iff hl0.ne']
    linarith
  rw [hc2] at hk
  have hd : (0 : ℚ) ≤ 2 * l / p := by positivity
  have hc0 : 0 ≤ c := by
    by_contra hneg
    push Not at hneg
    have : (l - 2 : ℚ) * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg.le
    linarith
  have hkl : 2 * l + 1 ≤ k := by
    have : ((2 * l + 1 : ℕ) : ℚ) ≤ k := by
      push_cast
      have := mul_nonneg hc0 hl0.le
      linarith
    exact_mod_cast this
  have hL' : (k : ℚ) * q ≤ e + 2 * κ + t0 + z + c * (κ + t0) := by
    have h3 : (2 * l * (k * q) : ℚ) ≤ 2 * l * (e + 2 * κ + t0 + z) + (k - (2 * l + 1)) * (κ + t0) := by
      have := (Nat.cast_le (α := ℚ)).2 hL
      rw [Nat.cast_add, Nat.cast_mul (k - (2 * l + 1)), Nat.cast_sub hkl] at this
      push_cast at this
      exact this
    rw [← hc1] at h3
    refine le_of_mul_le_mul_left ?_ hl0
    linarith
  have hU' : (e : ℚ) + 2 * s ≤ 4 * l * q + 2 * l * b + 2 * z := by exact_mod_cast hU
  have hb : (2 * l * b : ℚ) ≤ 2 * l / p * q := by
    have h3 : (p * b : ℚ) ≤ q := by exact_mod_cast h2
    have h4 : (2 * l * b : ℚ) = 2 * l / p * (p * b) := by
      field_simp
    rw [h4]
    exact mul_le_mul_of_nonneg_left h3 hd
  have h1' : (s : ℚ) + b + i + t0 + 2 ≤ 2 * (κ + i) := by
    rw [hq] at h1
    exact_mod_cast h1
  have hq' : (q : ℚ) = κ + i := by exact_mod_cast hq
  have hb0 : (0 : ℚ) ≤ b := Nat.cast_nonneg _
  have hi0 : (0 : ℚ) ≤ i := Nat.cast_nonneg _
  have hs0 : (0 : ℚ) ≤ c * s := mul_nonneg hc0 (Nat.cast_nonneg _)
  have a1 : (1 + c) * ((s : ℚ) + t0) ≤ (1 + c) * (2 * κ + i - 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have a2 := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℚ) q)
  have a3 : (4 * l + 2 * l / p + 3 * h + 7 + (3 * c - 3)) * (q : ℚ) =
      4 * l * q + 2 * l / p * q + 3 * (q * h) + (4 + 3 * c) * (κ + i) := by rw [← hq']; ring
  have a4 := mul_nonneg hc0 hi0
  rw [a3] at a2
  linarith

/-- **Theorem A.** Let `l ≥ 2`, `p ≥ 1` and `4l + 2l/p + 3 H_{p-1} + 7 + 3(k - 4l - 1)/(2l) ≤ k`, where `H_n` is the `n`-th harmonic
number. If `G` is `k`-connected, then `G` has `l` edge-disjoint 2-connected spanning subgraphs. -/
theorem packing_general (G : SimpleGraph V) {k l p : ℕ} (hl : 2 ≤ l) (hp : 1 ≤ p)
    (hk : 4 * l + 2 * l / p + 3 * harmonic (p - 1) + 7 + 3 * (k - 4 * l - 1) / (2 * l) ≤ (k : ℚ))
    (hG : IsKConnected G k) :
    ∃ H : Fin l → SimpleGraph V, (∀ i, H i ≤ G ∧ IsKConnected (H i) 2) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j) := by
  classical
  have hh : 0 ≤ harmonic (p - 1) := sum_nonneg fun i _ => by positivity
  have hk2 : 2 ≤ k := by
    by_contra hc
    have h1 : (k : ℚ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
    have h2 : (2 : ℚ) ≤ l := by exact_mod_cast hl
    have h3 : -(7 : ℚ) ≤ 3 * (k - 4 * l - 1) / (2 * l) := by
      rw [le_div_iff₀ (by linarith)]
      have := Nat.cast_nonneg (α := ℚ) k
      linarith
    have h4 : (0 : ℚ) ≤ 2 * l / p := by positivity
    linarith
  have hV3 : 3 ≤ Fintype.card V := by have := hG.1; omega
  have hV : 2 ≤ Fintype.card V := by omega
  obtain ⟨χ, hχ⟩ := exists_best hV G (l := l) (by omega)
  by_cases hall : ∃ j < l, ¬ Good (col G χ j) univ
  · exfalso
    have hN : 1 ≤ len V := Nat.one_le_pow _ _ (by omega)
    have h1 : univ ∉ (hier hV (col G χ) l).P 1 := main_univ_not_mem hall
    have hcard : ∀ D ∈ (hier hV (col G χ) l).P (len V), 2 * l + 1 ≤ D.card := fun D hD =>
      card_of_good_col G hl χ fun j hj => chunks_good hV (col G χ) l hj D hD
    obtain ⟨S, B, hS, hc1, hBp, hc2, hB⟩ := Hier.exists_charged (hier hV (col G χ) l) (len V) p
    have hS' := fun s hs => (⟨(hS s hs).1, (hS s hs).2.1, (hS s hs).2.2.2⟩ : _ ∧ _ ∧ _)
    have hU := upper hV G χ hχ S B hS' hB
    have hL := lower (hier hV (col G χ) l) hN h1 G hG hcard S hS'
    have hz := main_sum S (fun s => (hier hV (col G χ) l).rho (len V) s.2) hp (fun s hs => (hS s hs).2.2.1)
      fun r => (Nat.mul_le_mul_left r (card_le_card (filter_subset_filter _ subset_union_left))).trans (hc2 r)
    have hb := (Nat.mul_le_mul_left p (card_le_card fun s hs =>
      mem_filter.2 ⟨mem_union_right S hs, hBp s hs⟩)).trans (hc2 p)
    exact main_arith hl hp hh hk (main_rho_univ _ _) hc1 hb hz hU hL
  · push Not at hall
    refine ⟨fun i => col G χ i, fun i => ⟨fun u v h => h.1, (hall i i.2).isKConnected hV3⟩, fun i j hij => ?_⟩
    rw [SimpleGraph.disjoint_left]
    intro u v h h'
    exact hij (Fin.ext (h.2.symm.trans h'.2))

/-- The term `3(k - 4l - 1)/(2l)` is at most `3 + 3/l ≤ 9/2` for `k ≤ 6l + 3`. -/
theorem main_term {k l : ℕ} (hl : 2 ≤ l) (hk' : k ≤ 6 * l + 3) : 3 * ((k : ℚ) - 4 * l - 1) / (2 * l) ≤ 9 / 2 := by
  have h2 : (2 : ℚ) ≤ l := by exact_mod_cast hl
  have h3 : (k : ℚ) ≤ 6 * l + 3 := by exact_mod_cast hk'
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- **Theorem A, simple form.** If `4l + 2l/p + 3 H_{p-1} + 12 ≤ k ≤ 6l + 3` and `G` is `k`-connected, then `G` has `l` edge-disjoint
2-connected spanning subgraphs. -/
theorem packing_harmonic (G : SimpleGraph V) {k l p : ℕ} (hl : 2 ≤ l) (hp : 1 ≤ p) (hk' : k ≤ 6 * l + 3)
    (hk : 4 * l + 2 * l / p + 3 * harmonic (p - 1) + 12 ≤ (k : ℚ)) (hG : IsKConnected G k) :
    ∃ H : Fin l → SimpleGraph V, (∀ i, H i ≤ G ∧ IsKConnected (H i) 2) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j) := by
  refine packing_general G hl hp ?_ hG
  have := main_term hl hk'
  linarith

/-- The case `p = l`, with `H_{l-1} < log l + 2/3`: a condition on the constant `C`. -/
theorem packing_log_aux (G : SimpleGraph V) {k l : ℕ} {C : ℝ} (hl : 2 ≤ l)
    (hC : 9 * Real.log l + 3 * C ≤ 2 * l * (C - 11) + 3) (hk : 4 * l + 3 * Real.log l + C ≤ (k : ℝ)) (hG : IsKConnected G k) :
    ∃ H : Fin l → SimpleGraph V, (∀ i, H i ≤ G ∧ IsKConnected (H i) 2) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j) := by
  refine packing_general G hl (p := l) (by omega) ?_ hG
  have h2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hH : (harmonic (l - 1) : ℝ) ≤ Real.log l + 2 / 3 := by
    have h3 := (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant (l - 1)).trans Real.eulerMascheroniConstant_lt_two_thirds
    rw [Real.eulerMascheroniSeq, Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel] at h3
    linarith
  have h4 : 3 * ((k : ℝ) - 4 * l - 1) / (2 * l) ≤ k - 4 * l - 11 - 3 * Real.log l := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_nonneg (sub_nonneg.2 hk) (show (0 : ℝ) ≤ 2 * l - 3 by linarith)
    nlinarith
  have h5 : (2 * l / l : ℝ) = 2 := mul_div_cancel_right₀ _ (by linarith)
  have : ((4 * l + 2 * l / l + 3 * harmonic (l - 1) + 7 + 3 * (k - 4 * l - 1) / (2 * l) : ℚ) : ℝ) ≤ ((k : ℚ) : ℝ) := by
    push_cast
    rw [h5]
    linarith
  exact_mod_cast this

theorem main_log_le {x a : ℝ} (ha : 0 < a) (hx : 0 < x) : Real.log x ≤ Real.log a + (x / a - 1) := by
  have := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne'] at this
  linarith

/-- **Theorem B.** For `l ≥ 10`, every graph of connectivity at least `4l + 3 log l + 14` (natural logarithm) has `l` edge-disjoint
2-connected spanning subgraphs. -/
theorem packing_log (G : SimpleGraph V) {k l : ℕ} (hl : 10 ≤ l) (hk : 4 * l + 3 * Real.log l + 14 ≤ (k : ℝ))
    (hG : IsKConnected G k) :
    ∃ H : Fin l → SimpleGraph V, (∀ i, H i ≤ G ∧ IsKConnected (H i) 2) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j) := by
  refine packing_log_aux G (by omega) ?_ hk hG
  have h1 : (10 : ℝ) ≤ l := by exact_mod_cast hl
  have h2 := main_log_le (x := l) (a := 10) (by norm_num) (by linarith)
  have h3 : Real.log 10 ≤ 7 / 3 := by
    have h4 : Real.log ((10 : ℝ) ^ 3) ≤ 7 := by
      rw [Real.log_le_iff_le_exp (by norm_num), show (7 : ℝ) = (7 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
      calc (10 : ℝ) ^ 3 ≤ 2.718 ^ 7 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    rw [Real.log_pow] at h4
    push_cast at h4
    linarith
  linarith

/-- For `l ≥ 33` the constant `12` suffices. -/
theorem packing_log_twelve (G : SimpleGraph V) {k l : ℕ} (hl : 33 ≤ l) (hk : 4 * l + 3 * Real.log l + 12 ≤ (k : ℝ))
    (hG : IsKConnected G k) :
    ∃ H : Fin l → SimpleGraph V, (∀ i, H i ≤ G ∧ IsKConnected (H i) 2) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j) := by
  refine packing_log_aux G (by omega) ?_ hk hG
  have h1 : (33 : ℝ) ≤ l := by exact_mod_cast hl
  have h2 := main_log_le (x := l) (a := 2 ^ 5) (by norm_num) (by linarith)
  rw [Real.log_pow] at h2
  push_cast at h2
  linarith [Real.log_two_lt_d9]

/-- If `4l + 6p + 6 + ⌈2l/p⌉ ≤ k ≤ 6l + 3` and `G` is `k`-connected, then `G` has `l` edge-disjoint 2-connected spanning subgraphs. -/
theorem packing (G : SimpleGraph V) {k l p : ℕ} (hl : 2 ≤ l) (hp : 1 ≤ p) (hk : 2 * l + p * (4 * l + 6 * p + 6) ≤ p * k)
    (hk' : k ≤ 6 * l + 3) (hG : IsKConnected G k) :
    ∃ H : Fin l → SimpleGraph V, (∀ i, H i ≤ G ∧ IsKConnected (H i) 2) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j) := by
  refine packing_general G hl hp ?_ hG
  have h1 := main_term hl hk'
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have h2 : harmonic (p - 1) ≤ p - 1 := by
    have : harmonic (p - 1) ≤ ∑ i ∈ range (p - 1), (1 : ℚ) :=
      sum_le_sum fun i _ => inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos i)
    rwa [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_sub hp, Nat.cast_one] at this
  have h3 : (2 * l / p : ℚ) ≤ k - (4 * l + 6 * p + 6) := by
    rw [div_le_iff₀ (by linarith)]
    have : (2 * l + p * (4 * l + 6 * p + 6) : ℚ) ≤ p * k := by exact_mod_cast hk
    linarith
  linarith

/-- **Corollary.** For `l ≥ 21`, every graph of connectivity at least `4l + 7√l + 9` has `l` edge-disjoint 2-connected spanning
subgraphs. -/
theorem packing_sqrt (G : SimpleGraph V) {k l : ℕ} (hl : 21 ≤ l) (hk : (4 * l + 7 * Real.sqrt l + 9 : ℝ) ≤ k)
    (hG : IsKConnected G k) :
    ∃ H : Fin l → SimpleGraph V, (∀ i, H i ≤ G ∧ IsKConnected (H i) 2) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j) := by
  have hl' : (21 : ℝ) ≤ l := by exact_mod_cast hl
  set t : ℝ := Real.sqrt (l / 3) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t * t = l / 3 := Real.mul_self_sqrt (by positivity)
  have ht26 : (2.6 : ℝ) ≤ t := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  set r : ℝ := Real.sqrt l with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r * r = l := Real.mul_self_sqrt (by positivity)
  have hr45 : (4.5 : ℝ) ≤ r := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have htr : 12 * t ≤ 7 * r := by
    by_contra hc
    push Not at hc
    nlinarith
  set p : ℕ := ⌈t⌉₊ with hp
  have hp1 : t ≤ p := Nat.le_ceil t
  have hp2 : (p : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0
  have hp0 : (0 : ℝ) < p := by linarith
  have hpn : 1 ≤ p := by exact_mod_cast hp0
  set c : ℕ := ⌈(2 * l / p : ℝ)⌉₊ with hc
  have hc1 : (2 * l / p : ℝ) ≤ c := Nat.le_ceil _
  have hc2 : (c : ℝ) < 2 * l / p + 1 := Nat.ceil_lt_add_one (by positivity)
  have key : 6 * (p : ℝ) + 2 * l / p ≤ 12 * t + 2 := by
    have hl3 : (l : ℝ) = 3 * (t * t) := by linarith
    have : 2 * (l : ℝ) / p ≤ 12 * t + 2 - 6 * p := by
      rw [div_le_iff₀ hp0, hl3]
      nlinarith [mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hp2.le)]
    linarith
  have hb : ((4 * l + 6 * p + 6 + c : ℕ) : ℝ) < 4 * l + 7 * r + 9 := by
    push_cast
    linarith
  have h1 : 4 * l + 6 * p + 6 + c ≤ k := by
    have : ((4 * l + 6 * p + 6 + c : ℕ) : ℝ) < k := lt_of_lt_of_le hb hk
    exact_mod_cast this.le
  have h2 : 4 * l + 6 * p + 6 + c ≤ 6 * l + 3 := by
    have : ((4 * l + 6 * p + 6 + c : ℕ) : ℝ) < ((6 * l + 4 : ℕ) : ℝ) := by
      push_cast at hb ⊢
      nlinarith
    have := Nat.cast_lt.1 this
    omega
  refine packing G (p := p) (by omega) hpn ?_ h2 (hG.mono h1)
  have h3 : 2 * l ≤ p * c := by
    have : (2 * l : ℝ) ≤ p * c := by
      rw [div_le_iff₀ hp0] at hc1
      linarith
    exact_mod_cast this
  calc 2 * l + p * (4 * l + 6 * p + 6) ≤ p * c + p * (4 * l + 6 * p + 6) := by omega
    _ = p * (4 * l + 6 * p + 6 + c) := by ring

end Packing
