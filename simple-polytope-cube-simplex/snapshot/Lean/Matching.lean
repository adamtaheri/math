import Cell

namespace Kalai.Cell
open Finset

/-- A complementary facet of a facet through y must be the label
introduced by the corresponding pivot at y. -/
private theorem partner_at {P : Cell} {r c y i j : ℕ}
    (h : P.Valid (r+1)) (hy : y ∈ (P.sub c).V) (hi : i ∈ (P.sub c).D y)
    (hp : ∀ x ∈ (P.sub c).V, j ∈ (P.sub c).D x ↔ i ∉ (P.sub c).D x) :
    P.lab y i = j := by
  obtain ⟨hyv, hyc⟩ := mem_sub.mp hy
  obtain ⟨hic, hiy⟩ := mem_row_sub.mp hi
  obtain ⟨hl, hg, hr⟩ := h.step y hyv i hiy
  have hgc : P.go y i ∈ (P.sub c).V := by
    apply mem_sub.mpr
    refine ⟨hg, ?_⟩
    rw [hr]
    exact mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hic, hyc⟩)
  have hmiss : i ∉ (P.sub c).D (P.go y i) := by
    have hne : i ≠ P.lab y i := fun e => hl (e ▸ hiy)
    simp [hr, hne]
  obtain ⟨hjc, hj⟩ := mem_row_sub.mp ((hp _ hgc).mpr hmiss)
  rw [hr] at hj
  rcases mem_insert.mp hj with hj | hj
  · exact hj.symm
  · exact False.elim (((hp y hy).mp
      (mem_row_sub.mpr ⟨hjc, (mem_erase.mp hj).2⟩)) hi)

/-- A noncube with a cubical facet has either a pair of opposite
neighbors meeting elsewhere, or two facets disjoint from the given one. -/
theorem obstruction {P : Cell} {r c : ℕ} (h : P.Valid (r+1)) (hc : c ∈ P.L)
    (cb : (P.sub c).Cube) (hn : ¬ P.Cube) :
    (∃ i ∈ (P.sub c).L, ∃ j ∈ (P.sub c).L,
      (∀ x ∈ (P.sub c).V, j ∈ (P.sub c).D x ↔ i ∉ (P.sub c).D x) ∧
      i ≠ j ∧ ∃ x ∈ P.V, i ∈ P.D x ∧ j ∈ P.D x) ∨
    (∃ i ∈ P.L, i ≠ c ∧ i ∉ (P.sub c).L ∧
      ∃ j ∈ P.L, j ≠ c ∧ j ∉ (P.sub c).L ∧ i ≠ j) := by
  by_contra hno
  obtain ⟨y, hyv, hyc⟩ := mem_L.mp hc
  have hy : y ∈ (P.sub c).V := mem_sub.mpr ⟨hyv, hyc⟩
  have apart {i j : ℕ} (hi : i ∈ (P.sub c).L) (hj : j ∈ (P.sub c).L)
      (hp : ∀ x ∈ (P.sub c).V, j ∈ (P.sub c).D x ↔ i ∉ (P.sub c).D x)
      {x : ℕ} (hx : x ∈ P.V) (hxi : i ∈ P.D x) (hxj : j ∈ P.D x) : False := by
    have hne : i ≠ j := by
      intro e
      subst j
      have hs := hp y hy
      have hni : i ∉ (P.sub c).D y := fun hiy => (hs.mp hiy) hiy
      exact hni (hs.mpr hni)
    exact hno (.inl ⟨i, hi, j, hj, hp, hne, x, hx, hxi, hxj⟩)
  -- Every child label missing from the row at y has a partner in that row.
  have origin {j : ℕ} (hj : j ∈ (P.sub c).L) (hj' : j ∉ P.D y) :
      ∃ i ∈ (P.sub c).D y, P.lab y i = j ∧
        ∀ x ∈ P.V, i ∈ P.D x → j ∉ P.D x := by
    obtain ⟨i, hi, hp⟩ := cb j hj
    have hiy := (hp y hy).mpr (fun hm => hj' (mem_row_sub.mp hm).2)
    have hs (x : ℕ) (hx : x ∈ (P.sub c).V) :
        j ∈ (P.sub c).D x ↔ i ∉ (P.sub c).D x := by
      constructor
      · exact fun h1 h2 => ((hp x hx).mp h2) h1
      · intro h1
        by_contra h2
        exact h1 ((hp x hx).mpr h2)
    exact ⟨i, hiy, partner_at h hy hiy hs, fun _ hx => apart hi hj hs hx⟩
  obtain ⟨hl, hg, hr⟩ := h.step y hyv c hyc
  have hnew : P.lab y c ∈ P.D (P.go y c) := hr.symm ▸ mem_insert_self _ _
  have hne : P.lab y c ≠ c := fun e => hl (e.symm ▸ hyc)
  have hout : P.lab y c ∉ (P.sub c).L := by
    intro hs
    obtain ⟨i, hi, _, hsep⟩ := origin hs hl
    apply hsep _ hg _ hnew
    rw [hr]
    exact mem_insert_of_mem (mem_erase.mpr (mem_row_sub.mp hi))
  have only {j : ℕ} (hj : j ∈ P.L) (hjc : j ≠ c) (hj' : j ∉ (P.sub c).L) :
      P.lab y c = j := by
    by_contra hdiff
    exact hno (.inr ⟨_, row_sub hg hnew, hne, hout, j, hj, hjc, hj', hdiff⟩)
  -- Replacing every absent entry in the fixed row by its pivot label
  -- covers the target row. Equality follows because the rows have equal size.
  have cover (x : ℕ) (hx : x ∈ P.V) :
      P.D x = (P.D y).image (fun i => if i ∈ P.D x then i else P.lab y i) := by
    apply eq_of_subset_of_card_le
    · intro j hj
      apply mem_image.mpr
      by_cases hjy : j ∈ P.D y
      · exact ⟨j, hjy, ite_eq_left hj⟩
      by_cases hsub : j ∈ (P.sub c).L
      · obtain ⟨i, hi, he, hsep⟩ := origin hsub hjy
        have him : i ∉ P.D x := fun hxi => hsep x hx hxi hj
        exact ⟨i, (mem_row_sub.mp hi).2, (ite_eq_right him).trans he⟩
      · have hjc : j ≠ c := fun e => hjy (e.symm ▸ hyc)
        have hcm : c ∉ P.D x :=
          fun hcx => hsub (row_sub (mem_sub.mpr ⟨hx, hcx⟩) (mem_row_sub.mpr ⟨hjc, hj⟩))
        exact ⟨c, hyc, (ite_eq_right hcm).trans (only (row_sub hx hj) hjc hsub)⟩
    · exact card_image_le.trans (by rw [h.rank y hyv, h.rank x hx])
  have pair {i : ℕ} (hi : i ∈ P.D y) (x : ℕ) (hx : x ∈ P.V) :
      P.lab y i ∈ P.D x ↔ i ∉ P.D x := by
    constructor
    · intro hxj hxi
      by_cases hic : i = c
      · subst i
        exact hout (row_sub (mem_sub.mpr ⟨hx, hxi⟩) (mem_row_sub.mpr ⟨hne, hxj⟩))
      have hiy : i ∈ (P.sub c).D y := mem_row_sub.mpr ⟨hic, hi⟩
      have hiL := row_sub hy hiy
      obtain ⟨j, hj, hp⟩ := cb i hiL
      rw [partner_at h hy hiy hp] at hxj
      exact apart hiL hj hp hx hxi hxj
    · intro hxi
      rw [cover x hx]
      exact mem_image.mpr ⟨i, hi, ite_eq_right hxi⟩
  apply hn
  intro j hj
  by_cases hjy : j ∈ P.D y
  · obtain ⟨_, hgj, hrj⟩ := h.step y hyv j hjy
    refine ⟨P.lab y j, row_sub hgj ?_, pair hjy⟩
    rw [hrj]
    exact mem_insert_self _ _
  obtain ⟨x, hx, hxj⟩ := mem_L.mp hj
  rw [cover x hx] at hxj
  obtain ⟨i, hi, he⟩ := mem_image.mp hxj
  have hij : P.lab y i = j := by
    split at he
    · exact False.elim (hjy (he ▸ hi))
    · exact he
  rw [← hij]
  refine ⟨i, row_sub hyv hi, ?_⟩
  intro z hz
  rw [pair hi z hz, not_not]

end Kalai.Cell
