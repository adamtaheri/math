import LowerBound.Ladder
import Packing.Conn

/-! # Highly connected graphs without many edge-disjoint 2-connected spanning subgraphs -/

open Finset

namespace LowerBound

open Packing

/-- The blow-up of the ladder with `u` levels is `4 r`-connected. -/
theorem ladder_conn (u : ℕ) {r : ℕ} (hr : 1 ≤ r) : IsKConnected (blow (src (u := u)) tgt r) (4 * r) :=
  blow_conn _ _ hr (by omega) (by rw [card_LE]; omega) (by rw [card_LV]; omega) ladder_cut

/-- The blow-up of the ladder with `u` levels has at most `r (20 u + 4) / (12 u + 2)` edge-disjoint 2-connected spanning subgraphs. -/
theorem ladder_packing {u r l : ℕ} (H : Fin l → SimpleGraph (LV u × (LE' u × Fin r)))
    (hH : ∀ i, H i ≤ blow src tgt r ∧ IsKConnected (H i) 2) (hd : ∀ i j, i ≠ j → Disjoint (H i) (H j)) :
    l * (6 * u + 1) ≤ 2 * r * (5 * u + 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp
    · have := (hH ⟨0, hl⟩).2.1
      simp at this
  have h1 := sum_cnt_le src tgt H hd wt
  have h2 : ∀ i, 12 * u + 2 ≤ ∑ e, wt e * cnt src tgt (H i) e := fun i =>
    cost_bound _ fun σ hσ L hL => cut_two src tgt (by rw [card_LE]; nlinarith) (hH i).1 (hH i).2 σ hσ L hL
  have h3 := sum_le_sum fun (i : Fin l) (_ : i ∈ univ) => h2 i
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h3
  rw [sum_wt] at h1
  have := h3.trans h1
  nlinarith

/-- **Theorem 3(b).** If `4 r < 2 l (6 u + 1) / (5 u + 1)` there is a finite simple `4 r`-connected graph without `l` pairwise
edge-disjoint 2-connected spanning subgraphs. -/
theorem lower_bound_u (u : ℕ) {r l : ℕ} (hr : 1 ≤ r) (h : 2 * r * (5 * u + 1) < l * (6 * u + 1)) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), IsKConnected G (4 * r) ∧
      ¬ ∃ H : Fin l → SimpleGraph V, (∀ i, H i ≤ G ∧ IsKConnected (H i) 2) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j) := by
  refine ⟨LV u × (LE' u × Fin r), inferInstance, blow src tgt r, ladder_conn u hr, ?_⟩
  rintro ⟨H, hH, hd⟩
  exact absurd (ladder_packing H hH hd) (by omega)

/-- **The case `u = 1`** (bound `7 l / 3`). -/
theorem lower_bound_one {r l : ℕ} (hr : 1 ≤ r) (h : 12 * r < 7 * l) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), IsKConnected G (4 * r) ∧
      ¬ ∃ H : Fin l → SimpleGraph V, (∀ i, H i ≤ G ∧ IsKConnected (H i) 2) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j) :=
  lower_bound_u 1 hr (by omega)

/-- **The limit** (bound `12 l / 5`): for every multiple `4 r` of `4` below `12 l / 5` there is a `4 r`-connected graph without `l`
pairwise edge-disjoint 2-connected spanning subgraphs. -/
theorem lower_bound {r l : ℕ} (hr : 1 ≤ r) (h : 5 * r < 3 * l) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), IsKConnected G (4 * r) ∧
      ¬ ∃ H : Fin l → SimpleGraph V, (∀ i, H i ≤ G ∧ IsKConnected (H i) 2) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j) :=
  lower_bound_u (2 * r) hr (by nlinarith)

/-- The same for every connectivity `k` with `5 k + 15 < 12 l`. -/
theorem lower_bound_all {k l : ℕ} (h : 5 * k + 15 < 12 * l) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), IsKConnected G k ∧
      ¬ ∃ H : Fin l → SimpleGraph V, (∀ i, H i ≤ G ∧ IsKConnected (H i) 2) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j) := by
  classical
  obtain ⟨V, hV, G, hG, hn⟩ := lower_bound (r := max 1 ((k + 3) / 4)) (l := l) (le_max_left _ _) (by omega)
  exact ⟨V, hV, G, hG.mono (by omega), hn⟩

/-- A 16-connected graph without 7 edge-disjoint 2-connected spanning subgraphs. -/
theorem sixteen_seven : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), IsKConnected G 16 ∧
    ¬ ∃ H : Fin 7 → SimpleGraph V, (∀ i, H i ≤ G ∧ IsKConnected (H i) 2) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j) :=
  lower_bound_one (r := 4) (by omega) (by omega)

/-- No bound `c l + C` with `c < 12 / 5` suffices. -/
theorem no_linear_bound (c C : ℝ) (hc : c < 12 / 5) : ∃ l k : ℕ, c * l + C ≤ k ∧
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), IsKConnected G k ∧
      ¬ ∃ H : Fin l → SimpleGraph V, (∀ i, H i ≤ G ∧ IsKConnected (H i) 2) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 2 ((C + 4) / (12 - 5 * c)))
  have h2 : (2 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have h2' : 2 < m := by exact_mod_cast h2
  have h3 : (C + 4) / (12 - 5 * c) < m := lt_of_le_of_lt (le_max_right _ _) hm
  rw [div_lt_iff₀ (by linarith)] at h3
  refine ⟨5 * m, 12 * m - 4, ?_, lower_bound_all (by omega)⟩
  rw [Nat.cast_sub (by omega)]
  push_cast
  nlinarith

end LowerBound

#print axioms LowerBound.lower_bound_u
#print axioms LowerBound.lower_bound_one
#print axioms LowerBound.lower_bound
#print axioms LowerBound.lower_bound_all
#print axioms LowerBound.sixteen_seven
#print axioms LowerBound.no_linear_bound
