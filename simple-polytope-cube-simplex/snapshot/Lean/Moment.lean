import Base
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Kalai
open Finset

/-- Count every larger subset once for each distinguished member.
Removing that member identifies the same flags from the smaller side. -/
private theorem insertionCount (lab : ℕ → ℕ) (V : Finset ℕ) (j : ℕ) :
    (j + 1) * (∑ t ∈ V.powersetCard (j + 1), wt lab t) =
      ∑ s ∈ V.powersetCard j, ∑ i ∈ V \ s, wt lab (insert i s) := by
  rw [mul_sum]
  calc
    _ = ∑ t ∈ V.powersetCard (j + 1), ∑ _i ∈ t, wt lab t := by
      apply sum_congr rfl
      intro t ht
      rw [sum_const_nat (m := wt lab t) (fun _ _ => rfl), (mem_powersetCard.mp ht).2]
    _ = _ := by
      rw [sum_sigma', sum_sigma']
      refine sum_nbij' (fun p => ⟨p.1.erase p.2, p.2⟩)
        (fun p => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨t, i⟩ ht
        simp only [mem_sigma, mem_powersetCard, mem_sdiff] at ht ⊢
        obtain ⟨⟨htV, hc⟩, hi⟩ := ht
        exact ⟨⟨(erase_subset i t).trans htV, by rw [card_erase_of_mem hi, hc, Nat.add_sub_cancel]⟩,
          htV hi, notMem_erase i t⟩
      · rintro ⟨s, i⟩ hs
        simp only [mem_sigma, mem_powersetCard, mem_sdiff] at hs ⊢
        obtain ⟨⟨hsV, hc⟩, hiV, hi⟩ := hs
        exact ⟨⟨insert_subset hiV hsV, by rw [card_insert_of_notMem hi, hc]⟩, mem_insert_self i s⟩
      · rintro ⟨t, i⟩ ht
        simp only [mem_sigma] at ht
        simp only [insert_erase ht.2]
      · rintro ⟨s, i⟩ hs
        simp only [mem_sigma, mem_sdiff] at hs
        simp only [erase_insert hs.2.2]
      · rintro ⟨t, i⟩ ht
        simp only [mem_sigma] at ht
        simp only [insert_erase ht.2]

/-- Each selected index has at most L other indices with its label. -/
private theorem repeatedCount (lab : ℕ → ℕ) (V s : Finset ℕ) (L : ℕ)
    (hL : ∀ x ∈ V, (V.filter (fun i => lab i = lab x)).card ≤ L + 1)
    (hs : s ⊆ V) :
    ((V \ s).filter fun i => lab i ∈ s.image lab).card ≤ s.card * L := by
  let B := fun x => (V.filter fun i => lab i = lab x).erase x
  calc
    _ ≤ (s.biUnion B).card := by
      apply card_le_card
      intro i hi
      obtain ⟨h, h'⟩ := mem_filter.mp hi
      obtain ⟨hiV, his⟩ := mem_sdiff.mp h
      obtain ⟨x, hx, he⟩ := mem_image.mp h'
      have hne : i ≠ x := fun heq => his (heq.symm ▸ hx)
      exact mem_biUnion.mpr ⟨x, hx, mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hiV, he.symm⟩⟩⟩
    _ ≤ ∑ x ∈ s, (B x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ s, L := by
      apply sum_le_sum
      intro x hx
      have hc := hL x (hs hx)
      have hm : x ∈ V.filter (fun i => lab i = lab x) := mem_filter.mpr ⟨hs hx, rfl⟩
      unfold B
      rw [card_erase_of_mem hm]
      omega
    _ = _ := sum_const_nat fun _ _ => rfl

/-- The weight doubles if a new index repeats an existing label.
Otherwise its contribution remains unchanged. -/
private theorem insertionWeight (lab : ℕ → ℕ) (s : Finset ℕ) (i : ℕ) (hi : i ∉ s) :
    wt lab (insert i s) = wt lab s + if lab i ∈ s.image lab then wt lab s else 0 := by
  unfold wt
  rw [card_insert_of_notMem hi, image_insert]
  by_cases h : lab i ∈ s.image lab
  · have hc : (s.image lab).card ≤ s.card := card_image_le
    have he : s.card + 1 - (s.image lab).card = s.card - (s.image lab).card + 1 := by omega
    rw [insert_eq_of_mem h, he, pow_succ, Nat.mul_two, ite_eq_left h]
  · rw [card_insert_of_notMem h, Nat.add_sub_add_right, ite_eq_right h, Nat.add_zero]

/-- One step of the exponential moment estimate for sampling without replacement. -/
theorem momentStep (lab : ℕ → ℕ) (V : Finset ℕ) (L j : ℕ)
    (hL : ∀ x ∈ V, (V.filter (fun i => lab i = lab x)).card ≤ L + 1) :
    (j + 1) * (∑ s ∈ V.powersetCard (j + 1), wt lab s) ≤
    (V.card - j + j * L) * (∑ s ∈ V.powersetCard j, wt lab s) := by
  rw [insertionCount, mul_sum]
  apply sum_le_sum
  intro s hs
  obtain ⟨hsV, hc⟩ := mem_powersetCard.mp hs
  calc
    _ = ∑ i ∈ V \ s, (wt lab s + if lab i ∈ s.image lab then wt lab s else 0) := by
      apply sum_congr rfl
      exact fun i hi => insertionWeight lab s i (mem_sdiff.mp hi).2
    _ = ((V \ s).card + ((V \ s).filter fun i => lab i ∈ s.image lab).card) * wt lab s := by
      rw [sum_add_distrib, ← sum_filter, Nat.add_mul]
      exact congrArg₂ Nat.add (sum_const_nat fun _ _ => rfl) (sum_const_nat fun _ _ => rfl)
    _ ≤ _ := by
      rw [card_sdiff_of_subset hsV, ← hc]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (repeatedCount lab V s L hL hsV) _)

end Kalai
