import Progressions

/-! Merging two pieces with large mutual additive energy.
The ambient scale in all estimates is the size of X. No disjointness or
lower bound on the sizes of the pieces is needed. -/

open Finset
noncomputable section
namespace Equi
namespace EnergyMerge

/-- Pairs of representations of the same value of f. -/
private def collisions (S : Finset Pair) (f : Pair → ℂ) :=
  (S ×ˢ S).filter (fun p => f p.1 = f p.2)

private lemma count_collisions (S : Finset Pair) (f : Pair → ℂ) :
    (collisions S f).card = ∑ z ∈ S.image f, ((S.filter fun p => f p = z).card)^2 := by
  have maps : (collisions S f).toSet.MapsTo (fun p => f p.1) (S.image f) := by
    intro p hp
    exact mem_image_of_mem f (mem_product.mp (mem_filter.mp hp).1).1
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro z _
  rw [pow_two, ← card_product]
  apply congrArg Finset.card
  ext p
  simp only [collisions, mem_filter, mem_product]
  exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,⟨h.1.1.2,h.1.2.symm.trans h.2⟩⟩,
    fun h => ⟨⟨⟨h.1.1,h.2.1⟩,h.1.2.trans h.2.2.symm⟩,h.1.2⟩⟩

private def diff (p : Pair) : ℂ := p.1 - p.2

private def cross (A B : Finset ℂ) := (A ×ˢ B).image diff

private def fiber (A B : Finset ℂ) (t : ℂ) := (A ×ˢ B).filter (fun p => diff p = t)

/-- Swap the second entries of the two pairs. Equality of sums gives
equality of differences. The injection suffices for the needed bound. -/
private lemma energy_le_differences (A B : Finset ℂ) :
    energy A B ≤ ∑ z ∈ cross A B, (fiber A B z).card ^ 2 := by
  let g : Pair → ℂ := fun p => -(p.1+p.2)
  let swap : Pair × Pair → Pair × Pair := fun p =>
    ((p.1.1,p.2.2),(p.2.1,p.1.2))
  change (∑ z ∈ (A ×ˢ B).image g, (((A ×ˢ B).filter fun p => g p = z).card)^2) ≤ _
  unfold cross fiber
  rw [← count_collisions, ← count_collisions]
  apply card_le_card_of_injOn swap
  · intro p hp
    obtain ⟨mem, eq⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp mem
    obtain ⟨ha,hb⟩ := mem_product.mp h₁
    obtain ⟨hc,hd⟩ := mem_product.mp h₂
    refine mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨ha,hd⟩,mem_product.mpr ⟨hc,hb⟩⟩,?_⟩
    simp only [swap,diff,g] at eq ⊢
    linear_combination -eq
  · exact fun _ _ _ _ h => congrArg swap h

/-- A popular difference gives the overlap between A and an appropriate
translate of B. We keep its representations as ordered pairs. -/
private lemma popular {s : ℝ} (hs : 0 < s) {A B X : Finset ℂ}
    (ha : A ⊆ X) (hb : B ⊆ X)
    (rich : s^2 * (X.card : ℝ)^3 < (energy A B : ℝ)) :
    ∃ t : ℂ, s^2 * (X.card : ℝ) < (fiber A B t).card := by
  have total : (∑ t ∈ cross A B, ((fiber A B t).card : ℝ)) =
      (A.card : ℝ) * B.card := by
    have h := card_eq_sum_card_image diff (A ×ˢ B)
    rw [card_product] at h
    unfold cross fiber
    exact_mod_cast h.symm
  have est : (energy A B : ℝ) ≤
      ∑ t ∈ cross A B, ((fiber A B t).card : ℝ)^2 := by
    exact_mod_cast energy_le_differences A B
  by_contra! small
  apply (not_le_of_gt rich)
  calc
    (energy A B : ℝ) ≤ _ := est
    _ ≤ ∑ t ∈ cross A B, (s^2 * (X.card : ℝ)) * (fiber A B t).card := by
      apply sum_le_sum
      intro t _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (small t) (by positivity)
    _ = (s^2 * (X.card : ℝ)) * ((A.card : ℝ) * B.card) := by rw [← mul_sum, total]
    _ ≤ (s^2 * (X.card : ℝ)) * ((X.card : ℝ) * X.card) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (Nat.cast_le.mpr (card_le_card ha)) (Nat.cast_le.mpr (card_le_card hb))
          (by positivity) (by positivity)) (by positivity)
    _ = s^2 * (X.card : ℝ)^3 := by ring

/-- The counting injection behind the Ruzsa triangle inequality.
For z = a - b and t = u - v, record (a - u, v - b). The sum
of the recorded coordinates is z - t, recovering z first. -/
private lemma cross_bound (A B : Finset ℂ) (t : ℂ) :
    (cross A B).card * (fiber A B t).card ≤ (differences A).card * (differences B).card := by
  have rep : ∀ z ∈ cross A B, ∃ p ∈ A ×ˢ B, diff p = z := fun _ h => mem_image.mp h
  choose! r hr he using rep
  let F : ℂ × Pair → Pair := fun x => ((r x.1).1 - x.2.1, x.2.2 - (r x.1).2)
  have recover (x : ℂ × Pair) (hx : x ∈ cross A B ×ˢ fiber A B t) :
      (F x).1 + (F x).2 = x.1 - t := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hx
    have h₃ := he x.1 h₁
    have h₄ := (mem_filter.mp h₂).2
    simp only [F, diff] at h₃ h₄ ⊢
    linear_combination h₃ - h₄
  rw [← card_product, ← card_product]
  apply card_le_card_of_injOn F
  · intro x hx
    obtain ⟨h₁,h₂⟩ := mem_product.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp (hr x.1 h₁)
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp h₂).1
    exact mem_product.mpr ⟨mem_image.mpr ⟨((r x.1).1,x.2.1),mem_product.mpr ⟨ha,hu⟩,rfl⟩,
      mem_image.mpr ⟨(x.2.2,(r x.1).2),mem_product.mpr ⟨hv,hb⟩,rfl⟩⟩
  · intro x hx y hy eq
    have h : x.1 = y.1 := sub_left_inj.mp (by rw [← recover x hx, eq, recover y hy])
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
    simp only [h, sub_right_inj, sub_left_inj] at h₁ h₂
    exact Prod.ext h (Prod.ext h₁ h₂)

private lemma difference_union (A B : Finset ℂ) :
    (differences (A ∪ B)).card ≤
      (differences A).card + (differences B).card + 2 * (cross A B).card := by
  let S := cross A B
  have sub : differences (A ∪ B) ⊆
      (differences A ∪ differences B) ∪ (S ∪ S.image Neg.neg) := by
    intro z hz
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    rcases mem_union.mp ha with aA|aB <;> rcases mem_union.mp hb with bA|bB
    · exact mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨aA,bA⟩,rfl⟩))
    · exact mem_union_right _ (mem_union_left _
        (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨aA,bB⟩,rfl⟩))
    · have h : b-a ∈ S := mem_image.mpr ⟨(b,a),mem_product.mpr ⟨bA,aB⟩,rfl⟩
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨b-a,h,neg_sub b a⟩))
    · exact mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨aB,bB⟩,rfl⟩))
  refine (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) ?_))
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)

end EnergyMerge
open EnergyMerge

/-- Merging pieces with additive energy above the threshold preserves
a uniform difference bound. The new coefficient is 2 C + 2 C² / s². -/
theorem mergeBound : ∀ s : ℝ, 0 < s → ∀ C : ℝ, 0 < C → ∃ D : ℝ, C ≤ D ∧
    ∀ A B X : Finset ℂ, A ⊆ X → B ⊆ X →
      (differences A).card ≤ C * (X.card : ℝ) →
      (differences B).card ≤ C * (X.card : ℝ) →
      s^2 * (X.card : ℝ)^3 < (energy A B : ℝ) →
      (differences (A ∪ B)).card ≤ D * (X.card : ℝ) := by
  intro s hs C hC
  refine ⟨2*C + 2*(C^2/s^2), ?_, ?_⟩
  · have pos : 0 < C^2/s^2 := by positivity
    linarith
  intro A B X ha hb da db rich
  obtain ⟨t, large⟩ := popular hs ha hb rich
  have size : 0 < (X.card : ℝ) := by
    by_cases he : X = ∅
    · subst X
      obtain rfl := subset_empty.mp ha
      simp [fiber] at large
    exact Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr he))
  have cross_small : ((cross A B).card : ℝ) ≤ (C^2/s^2) * X.card := by
    apply le_of_mul_le_mul_right _ (show 0 < s^2 * (X.card : ℝ) by positivity)
    calc
      ((cross A B).card : ℝ) * (s^2 * X.card) ≤
          ((cross A B).card : ℝ) * (fiber A B t).card :=
        mul_le_mul_of_nonneg_left large.le (by positivity)
      _ ≤ ((differences A).card : ℝ) * (differences B).card := by
        exact_mod_cast cross_bound A B t
      _ ≤ (C * X.card) * (C * X.card) :=
        mul_le_mul da db (by positivity) (by positivity)
      _ = (C^2/s^2 * X.card) * (s^2 * X.card) := by field_simp
  have union_bound : ((differences (A ∪ B)).card : ℝ) ≤
      (differences A).card + (differences B).card + 2 * ((cross A B).card : ℝ) := by
    exact_mod_cast difference_union A B
  linarith only [union_bound, da, db, cross_small]

#print axioms mergeBound
end Equi
