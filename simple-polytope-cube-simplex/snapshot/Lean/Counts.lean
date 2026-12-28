import Gap
import Flags

namespace Kalai.Cell

open Finset

/-- The k-faces that are not cubes. -/
noncomputable def bad (P : Cell) (k : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (P.faces k).filter (fun s => ¬ (P.face s).Cube)

/-- Every k-face contributes the baseline weight, and each noncube
contributes at least a further quarter of that baseline. -/
theorem weighted_count {P : Cell} {d : ℕ} (h : P.Valid d) (k : ℕ) :
    2^k * (4 * (P.faces k).card + (P.bad k).card) ≤
    4 * (∑ s ∈ P.faces k, (P.face s).W) := by
  classical
  have hc : 4 * (P.faces k).card + (P.bad k).card =
      ∑ s ∈ P.faces k, (4 + if ¬ (P.face s).Cube then 1 else 0 : ℕ) := by
    rw [sum_add_distrib, ← sum_filter, sum_const_nat (m := 4) (fun _ _ => rfl),
      sum_const_nat (m := 1) (fun _ _ => rfl), Nat.mul_one, Nat.mul_comm 4]
    rfl
  rw [hc, mul_sum, mul_sum]
  apply sum_le_sum
  intro s hs
  have hv := faceValid h hs
  by_cases hb : ¬ (P.face s).Cube
  · rw [ite_eq_left hb, Nat.mul_comm]
    exact gap hv hb
  · rw [ite_eq_right hb, Nat.add_zero, Nat.mul_comm]
    exact Nat.mul_le_mul_left 4 (lower hv)

/-- A strict deficit in the noncube count guarantees a cube. -/
theorem alt {P : Cell} {k : ℕ} (he : (P.bad k).card < (P.faces k).card) :
    ∃ s ∈ P.faces k, (P.face s).Cube := by
  classical
  by_contra hn
  have sub : P.faces k ⊆ P.bad k := by
    intro s hs
    exact mem_filter.mpr ⟨hs, fun hb => hn ⟨s, hs, hb⟩⟩
  exact he.not_ge (card_le_card sub)

/-- Every admissible rank occurs. -/
theorem faces_pos {P : Cell} {d k : ℕ} (h : P.Valid d) (hk : k ≤ d) :
    0 < (P.faces k).card := by
  obtain ⟨x, hx⟩ := h.ne
  obtain ⟨t, ht, hc⟩ := exists_subset_card_eq (hk.trans (h.rank x hx).ge)
  exact card_pos.mpr ⟨P.D x \ t, mem_biUnion.mpr ⟨x, hx,
    mem_image.mpr ⟨t, mem_powersetCard.mpr ⟨ht, hc⟩, rfl⟩⟩⟩

/-- The rank-zero faces are precisely the distinct full vertex rows. -/
theorem faces_zero {P : Cell} {d : ℕ} (h : P.Valid d) : (P.faces 0).card = P.V.card := by
  have he : P.faces 0 = P.V.image P.D := by
    ext s
    simp [faces, eq_comm]
  rw [he, card_image_of_injOn h.inj]

end Kalai.Cell
