import Base
namespace Kalai

open Finset

/-- Enlarging a set creates at most one new label for each new index. -/
theorem wt_mono (lab : ℕ → ℕ) {s t : Finset ℕ} (h : s ⊆ t) : wt lab s ≤ wt lab t := by
  have hu := card_union_le (s.image lab) ((t \ s).image lab)
  rw [← image_union, union_sdiff_of_subset h] at hu
  have hd : ((t \ s).image lab).card ≤ (t \ s).card := card_image_le
  have ht := card_sdiff_add_card_eq_card h
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

private theorem double_sum_le {s : Finset ℕ} {f g : ℕ → ℕ}
    (h : ∀ i ∈ s, 2 * f i ≤ g i) :
    2 * (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, Nat.mul_add]
    exact Nat.add_le_add (h i (mem_insert_self i s))
      (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Deleting an index halves the weight whenever another index has the same label.
There are at most as many exceptions as there are labels. -/
theorem deletion (lab : ℕ → ℕ) (s : Finset ℕ) :
    2 * (∑ i ∈ s, wt lab (s.erase i)) ≤ (s.card + (s.image lab).card) * wt lab s := by
  let unique := fun i => lab i ∉ (s.erase i).image lab
  have hc : (s.filter unique).card ≤ (s.image lab).card := by
    have hj : Set.InjOn lab ↑(s.filter unique) := by
      intro i hi j hj hij
      by_contra hne
      exact (mem_filter.mp hi).2 (mem_image.mpr
        ⟨j, mem_erase.mpr ⟨Ne.symm hne, (mem_filter.mp hj).1⟩, hij.symm⟩)
    rw [← card_image_of_injOn hj]
    exact card_le_card (image_subset_image (filter_subset _ _))
  calc
    2 * (∑ i ∈ s, wt lab (s.erase i))
        ≤ ∑ i ∈ s, (wt lab s + if unique i then wt lab s else 0) := by
      apply double_sum_le
      intro i hi
      by_cases hu : unique i
      · rw [ite_eq_left hu, two_mul]
        exact Nat.add_le_add (wt_mono lab (erase_subset i s)) (wt_mono lab (erase_subset i s))
      · rw [ite_eq_right hu, Nat.add_zero]
        have hm : lab i ∈ (s.erase i).image lab := not_not.mp hu
        have he : (s.erase i).image lab = s.image lab := by
          calc
            _ = insert (lab i) ((s.erase i).image lab) := (insert_eq_of_mem hm).symm
            _ = _ := by rw [← image_insert, insert_erase hi]
        have hsize : ((s.erase i).image lab).card ≤ (s.erase i).card := card_image_le
        have hd := card_erase_add_one hi
        have hexp : s.card - (s.image lab).card =
            (s.erase i).card - ((s.erase i).image lab).card + 1 := by
          rw [← he]
          omega
        unfold wt
        rw [hexp, pow_succ, Nat.mul_comm]
    _ = s.card * wt lab s + (s.filter unique).card * wt lab s := by
      rw [sum_add_distrib, ← sum_filter]
      exact congrArg₂ Nat.add (sum_const_nat fun _ _ => rfl) (sum_const_nat fun _ _ => rfl)
    _ ≤ _ := by rw [Nat.add_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _

end Kalai
