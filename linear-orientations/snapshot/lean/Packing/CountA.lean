import Packing.Critical
import Packing.Exchange
import Packing.Tree

/-! # Counting along a refinement sequence (helper lemmas for `Count.lean`) -/

open Finset

namespace Packing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `u,v` in a common member -/
def cntCov (P : Finset (Finset V)) (e : V × V) : Prop := ∃ D ∈ P, e.1 ∈ D ∧ e.2 ∈ D

namespace Hier
variable (T : Hier V)

theorem cnt_sub {i i' : ℕ} (h : i ≤ i') {A D : Finset V} (hA : A ∈ T.P i) (hD : D ∈ T.P i') {u v : V}
    (huv : u ≠ v) (h1 : u ∈ A) (h2 : v ∈ A) (h3 : u ∈ D) (h4 : v ∈ D) : D ⊆ A := by
  obtain ⟨X, hX, hDX⟩ := T.refine_le h D hD
  rwa [(T.forest i).eq_of_mem hA hX huv h1 h2 (hDX h3) (hDX h4)]

theorem cnt_two {i : ℕ} {D : Finset V} (hD : D ∈ T.P i) : ∃ u v, u ∈ D ∧ v ∈ D ∧ u ≠ v := by
  have := (T.forest i).1 D hD
  obtain ⟨u, hu, v, hv, h⟩ := Finset.one_lt_card.1 this
  exact ⟨u, v, hu, hv, h⟩

theorem cnt_two' {i : ℕ} {D : Finset V} (hD : D ∈ T.P i) {x : V} (hx : x ∈ D) : ∃ v ∈ D, x ≠ v := by
  have := (T.forest i).1 D hD
  obtain ⟨u, hu, v, hv, h⟩ := Finset.one_lt_card.1 this
  by_cases h' : x = u
  · exact ⟨v, hv, by rw [h']; exact h⟩
  · exact ⟨u, hu, h'⟩

/-- every member of the next family is inside exactly one member -/
theorem cnt_sum_inside (i : ℕ) (f : Finset V → ℤ) :
    ∑ A ∈ T.P i, ∑ D ∈ inside (T.P (i + 1)) A, f D = ∑ D ∈ T.P (i + 1), f D := by
  unfold inside
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro D hD
  obtain ⟨X, hX, hDX⟩ := T.refine i D hD
  rw [Finset.sum_eq_single_of_mem X hX, ite_eq_left hDX]
  intro A hA hne
  rw [ite_eq_right]
  intro hDA
  obtain ⟨u, v, hu, hv, huv⟩ := T.cnt_two hD
  exact hne ((T.forest i).eq_of_mem hA hX huv (hDA hu) (hDA hv) (hDX hu) (hDX hv))

theorem cnt_tele (i : ℕ) :
    ∑ A ∈ T.P i, (pot (T.P (i + 1)) A - 2) =
      ∑ D ∈ T.P (i + 1), (2 - (D.card : ℤ)) - ∑ D ∈ T.P i, (2 - (D.card : ℤ))
        + ∑ A ∈ T.P i, ((iso (T.P (i + 1)) A).card : ℤ) := by
  rw [← T.cnt_sum_inside i, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.sum_sub_distrib]
  simp only [pot, pieces, Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

theorem cnt_cov_mono {i i' : ℕ} (h : i ≤ i') {e : V × V} (he : cntCov (T.P i') e) : cntCov (T.P i) e := by
  obtain ⟨D, hD, h1, h2⟩ := he
  obtain ⟨X, hX, hDX⟩ := T.refine_le h D hD
  exact ⟨X, hX, hDX h1, hDX h2⟩

open Classical in
theorem cnt_split (X : Finset (V × V)) (hX : ∀ e ∈ X, e.1 ≠ e.2) (n : ℕ) :
    (X.filter fun e => ¬ cntCov (T.P n) e).card =
      ∑ i ∈ range n, ∑ A ∈ T.P i, (X.filter fun e => (e.1 ∈ A ∧ e.2 ∈ A) ∧ ¬ cntCov (T.P (i + 1)) e).card := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _ h
    exact h ⟨univ, by rw [T.zero]; simp, by simp, by simp⟩
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← Finset.card_biUnion, ← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h : cntCov (T.P n) e
        · obtain ⟨D, hD, h3⟩ := h
          exact Or.inr ⟨D, hD, h1, h3, h2⟩
        · exact Or.inl ⟨h1, h⟩
      · rintro (⟨h1, h2⟩ | ⟨D, hD, h1, h3, h2⟩)
        · exact ⟨h1, fun h => h2 (T.cnt_cov_mono (Nat.le_succ n) h)⟩
        · exact ⟨h1, h2⟩
    · rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_filter, Finset.mem_biUnion] at h1 h2
      obtain ⟨D, hD, _, h3, _⟩ := h2
      exact h1.2 ⟨D, hD, h3⟩
    · intro A hA B hB hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne ((T.forest n).eq_of_mem hA hB (hX e h1.1) h1.2.1.1 h1.2.1.2 h2.2.1.1 h2.2.1.2)

/-- two tokens `(i,A)`, `(i',A')` at the same vertex with `A ⊆ A'` are equal -/
theorem cnt_token_eq {i i' : ℕ} {A A' : Finset V} {x : V} (hA : A ∈ T.P i) (hA' : A' ∈ T.P i')
    (hx : x ∈ iso (T.P (i + 1)) A) (hx' : x ∈ iso (T.P (i' + 1)) A') (h : A ⊆ A') : i = i' ∧ A = A' := by
  simp only [iso, inside, Finset.mem_filter] at hx hx'
  obtain ⟨y, hy, hxy⟩ := T.cnt_two' hA hx.1
  rcases lt_trichotomy i i' with hlt | heq | hlt
  · exfalso
    obtain ⟨D, hD, hD'⟩ := T.refine_le (i := i + 1) (i' := i') hlt A' hA'
    exact hx.2 D ⟨hD, T.cnt_sub (Nat.le_succ i) hA hD hxy hx.1 hy (hD' (h hx.1)) (hD' (h hy))⟩ (hD' (h hx.1))
  · subst heq
    exact ⟨rfl, (T.forest i).eq_of_mem hA hA' hxy hx.1 hy (h hx.1) (h hy)⟩
  · exfalso
    obtain ⟨D, hD, hD'⟩ := T.refine_le (i := i' + 1) (i' := i) hlt A hA
    exact hx'.2 D ⟨hD, T.cnt_sub (Nat.le_succ i') hA' hD hxy (h hx.1) (h hy) (hD' hx.1) (hD' hy)⟩ (hD' hx.1)

/-- following a vertex down until it is isolated -/
theorem cnt_drop (n : ℕ) : ∀ (a : ℕ) (A : Finset V), A ∈ T.P a → ∀ x ∈ iso (T.P (a + n + 1)) A,
    ∃ i, i ≤ a + n ∧ ∃ A' ∈ T.P i, A' ⊆ A ∧ x ∈ iso (T.P (i + 1)) A' := by
  induction n with
  | zero => intro a A hA x hx; exact ⟨a, le_rfl, A, hA, Finset.Subset.refl _, hx⟩
  | succ n ih =>
    intro a A hA x hx
    by_cases h : x ∈ iso (T.P (a + 1)) A
    · exact ⟨a, by omega, A, hA, Finset.Subset.refl _, h⟩
    · simp only [iso, inside, Finset.mem_filter, not_and, not_forall, not_not] at h hx
      obtain ⟨D, ⟨hD, hDA⟩, hxD⟩ := h hx.1
      obtain ⟨i, hi, A', hA', hs, hx'⟩ := ih (a + 1) D hD x (by
        simp only [iso, inside, Finset.mem_filter]
        refine ⟨hxD, fun D' hD' => hx.2 D' ⟨?_, hD'.2.trans hDA⟩⟩
        have : a + (n + 1) + 1 = a + 1 + n + 1 := by omega
        rw [this]; exact hD'.1)
      exact ⟨i, by omega, A', hA', hs.trans hDA, hx'⟩

end Hier
end Packing
