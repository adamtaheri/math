import Cell
import Deletion
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Kalai.Cell
open Finset

/-- The old facets and the distinct entering facets are disjoint subsets of L. -/
private theorem labelsFit {P : Cell} {r x : ℕ} (h : P.Valid r) (hx : x ∈ P.V) :
    (P.D x).card + ((P.D x).image (P.lab x)).card ≤ P.L.card := by
  have hd : Disjoint (P.D x) ((P.D x).image (P.lab x)) := by
    apply disjoint_left.mpr
    intro j hj h'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h'
    exact (h.step x hx i hi).1 hj
  rw [← card_union_of_disjoint hd]
  apply card_le_card
  apply union_subset (row_sub hx)
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  obtain ⟨_, hy, he⟩ := h.step x hx i hi
  exact row_sub hy (by rw [he]; exact mem_insert_self _ _)

/-- Sum the weights of incident facets, then exchange the order of summation. -/
private theorem facetMass (P : Cell) :
    (∑ i ∈ P.L, (P.sub i).W) =
    ∑ x ∈ P.V, ∑ i ∈ P.D x, wt (P.lab x) ((P.D x).erase i) := by
  simp only [W, mass, sub, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [← sum_filter, filter_mem_eq_of_subset (row_sub hx)]

/-- The mean facet weight is at most half of the ambient weight. -/
theorem average {P : Cell} {r : ℕ} (h : P.Valid r) :
    2 * (∑ i ∈ P.L, (P.sub i).W) ≤ P.L.card * P.W := by
  rw [facetMass, W, mass, mul_sum, mul_sum]
  apply sum_le_sum
  intro x hx
  exact (deletion (P.lab x) (P.D x)).trans (Nat.mul_le_mul_right _ (labelsFit h hx))

end Kalai.Cell
