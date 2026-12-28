import Cell

namespace Kalai.Cell

open Finset
variable {P : Cell} {r x i j : ℕ}

/-- Keeping i fixed restricts the old pivot maps without identifying labels. -/
theorem Valid.sub (h : P.Valid (r+1)) (hi : i ∈ P.L) : (P.sub i).Valid r := by
  constructor
  · obtain ⟨v, hv, hvi⟩ := mem_L.mp hi
    exact ⟨v, mem_sub.mpr ⟨hv, hvi⟩⟩
  · intro v hv
    obtain ⟨hv, hvi⟩ := mem_sub.mp hv
    change ((P.D v).erase i).card = r
    have := card_erase_add_one hvi
    rw [h.rank v hv] at this
    omega
  · intro v hv w hw he
    obtain ⟨hv, hvi⟩ := mem_sub.mp hv
    obtain ⟨hw, hwi⟩ := mem_sub.mp hw
    apply h.inj hv hw
    rw [← insert_erase hvi, ← insert_erase hwi]
    exact congrArg (insert i) he
  · intro v hv j hj
    obtain ⟨hv, hvi⟩ := mem_sub.mp hv
    obtain ⟨hne, hj⟩ := mem_row_sub.mp hj
    obtain ⟨hf, hn, he⟩ := h.step v hv j hj
    refine ⟨fun hm => hf (mem_row_sub.mp hm).2, mem_sub.mpr ⟨hn, ?_⟩, ?_⟩
    · change i ∈ P.D (P.go v j)
      rw [he]
      exact mem_insert_of_mem (mem_erase.mpr ⟨hne.symm,hvi⟩)
    · change (P.D (P.go v j)).erase i =
        insert (P.lab v j) (((P.D v).erase i).erase j)
      have hf' : P.lab v j ≠ i := fun he => hf (he ▸ hvi)
      rw [he, erase_insert_of_ne hf', erase_right_comm]

theorem comp_label (h : P.Valid r) (hx : x ∈ P.V) (hi : i ∈ P.D x)
    (hc : ∀ v ∈ P.V, j ∈ P.D v ↔ i ∉ P.D v) : P.lab x i = j := by
  obtain ⟨hnew, hgo, he⟩ := h.step x hx i hi
  have hn : i ∉ P.D (P.go x i) := by
    rw [he]
    simp [show i ≠ P.lab x i from fun he => hnew (he ▸ hi)]
  have hj := (hc _ hgo).mpr hn
  rw [he] at hj
  rcases mem_insert.mp hj with e|e
  · exact e.symm
  · exact ((hc x hx).mp (mem_of_mem_erase e) hi).elim

theorem single_weight (h : P.Valid r) (hb : P.Cube) (hx : x ∈ P.V) :
    wt (P.lab x) (P.D x) = 1 := by
  have hn : Set.InjOn (P.lab x) ↑(P.D x) := by
    intro a ha b hbb he
    obtain ⟨m, _, hm⟩ := hb a (row_sub hx ha)
    have hma := comp_label h hx ha hm
    obtain ⟨_, hgo, he'⟩ := h.step x hx b hbb
    by_contra hne
    have hmem : m ∈ P.D (P.go x b) := by
      rw [he', ← hma, he]
      exact mem_insert_self _ _
    apply (hm _ hgo).mp hmem
    rw [he']
    exact mem_insert_of_mem (mem_erase.mpr ⟨hne,ha⟩)
  simp [wt, card_image_of_injOn hn]

theorem cube_total (h : P.Valid r) (hb : P.Cube) : P.W = P.V.card := by
  unfold W mass
  rw [sum_const_nat (m := 1) fun x hx => single_weight h hb hx, Nat.mul_one]

theorem positive_weight (l : ℕ → ℕ) (s : Finset ℕ) : 1 ≤ wt l s := by
  exact Nat.pow_pos (by decide : 0 < 2)

theorem double_weight {l : ℕ → ℕ} {s : Finset ℕ}
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) (he : l i = l j) : 2 ≤ wt l s := by
  have hh : (s.image l).card < s.card := by
    refine lt_of_le_of_ne card_image_le ?_
    intro heq
    exact hne (injOn_of_card_image_eq heq hi hj he)
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ s.card - (s.image l).card by omega)

end Kalai.Cell
