module
public import Letac.Basic

/-!
The least offset where either normalised weight is below one occurs
on both dice. Its only representations use one of the two base labels.
-/
public section
noncomputable section
namespace Letac
open Finset

private def drops (D : Die) : Finset ℤ :=
  (D.s.filter fun k => D.x k < 1).image fun k => k - D.base

private theorem one_of_no_drop {D : Die} {k : ℤ} (hk : k ∈ D.s) (hle : D.x k ≤ 1)
    (hd : k - D.base ∉ drops D) : D.x k = 1 :=
  hle.eq_of_not_lt fun hlt => hd (mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,hlt⟩,rfl⟩)

private theorem fair_of_no_drop {D : Die} (hle : ∀ k ∈ D.s, D.x k ≤ 1)
    (hn : ¬ (drops D).Nonempty) : D.Fair := by
  have hw (k : ℤ) (hk : k ∈ D.s) : D.w k = D.w D.base :=
    (div_eq_one_iff_eq (D.pos _ D.base_mem).ne').mp
      (one_of_no_drop hk (hle k hk) fun hm => hn ⟨_,hm⟩)
  exact fun i hi j hj => (hw i hi).trans (hw j hj).symm

variable {A B : Die}

/-- The first departures from unit weight occur at the same offset and sum to one. -/
theorem Flat.first (h : Flat A B) (hf : ¬ (A.Fair ∧ B.Fair)) :
    ∃ i ∈ A.s, ∃ j ∈ B.s, i - A.base = j - B.base ∧
      A.x i < 1 ∧ B.x j < 1 ∧ A.x i + B.x j = 1 ∧
      (∀ k ∈ A.s, k < i → A.x k = 1) ∧ (∀ k ∈ B.s, k < j → B.x k = 1) := by
  have u := h.normalize
  let s := drops A ∪ drops B
  have hs : s.Nonempty := by
    by_contra hn
    exact hf ⟨fair_of_no_drop (fun _ => u.left_le) (fun ha => hn (ha.mono subset_union_left)),
      fair_of_no_drop (fun _ => u.right_le) (fun hb => hn (hb.mono subset_union_right))⟩
  let d := s.min' hs
  let i := d + A.base
  let j := d + B.base
  let n := d + A.base + B.base
  have hA (k : ℤ) (hk : k ∈ A.s) (hlt : k < i) : A.x k = 1 := by
    apply one_of_no_drop hk (u.left_le hk)
    intro hd
    have : d ≤ k - A.base := min'_le s _ (mem_union_left _ hd)
    omega
  have hB (k : ℤ) (hk : k ∈ B.s) (hlt : k < j) : B.x k = 1 := by
    apply one_of_no_drop hk (u.right_le hk)
    intro hd
    have : d ≤ k - B.base := min'_le s _ (mem_union_right _ hd)
    omega
  have hcell : ∃ a ∈ A.s, ∃ b ∈ B.s, a+b = n ∧ A.x a * B.x b < 1 := by
    rcases mem_union.mp (min'_mem s hs) with ha | hb
    · obtain ⟨a,ha,he⟩ := mem_image.mp ha
      obtain ⟨ha,hlt⟩ := mem_filter.mp ha
      exact ⟨a,ha,B.base,B.base_mem,by omega,by simpa using hlt⟩
    · obtain ⟨b,hb,he⟩ := mem_image.mp hb
      obtain ⟨hb,hlt⟩ := mem_filter.mp hb
      exact ⟨A.base,A.base_mem,b,hb,by omega,by simpa using hlt⟩
  obtain ⟨a,ha,b,hb,hab,hlt⟩ := hcell
  have hsum := u a ha b hb
  rw [hab] at hsum
  -- A pair strictly inside this diagonal would already have mass one.
  have hsub : fiber A B n ⊆ {(i,B.base),(A.base,j)} := by
    rintro ⟨k,l⟩ ht
    obtain ⟨hk,hl,he⟩ := (mem_fiber A B).mp ht
    simp only [mem_insert,mem_singleton,Prod.mk.injEq]
    have := A.le_label hk
    have := B.le_label hl
    by_cases hk' : k = A.base
    · exact Or.inr ⟨hk',by omega⟩
    by_cases hl' : l = B.base
    · exact Or.inl ⟨by omega,hl'⟩
    have hone : A.x k * B.x l = 1 := by
      rw [hA k hk (by omega), hB l hl (by omega), one_mul]
    have hne : b ≠ l := by
      intro hbl
      have hak : a = k := by omega
      rw [hak,hbl,hone] at hlt
      exact lt_irrefl _ hlt
    have hc := u.cross ha hb hk hl hne (hab.trans he.symm)
    linarith [mul_pos (A.x_pos ha) (B.x_pos hb)]
  have hm : (a,b) ∈ fiber A B n := (mem_fiber A B).mpr ⟨ha,hb,hab⟩
  have htwo : 2 ≤ (fiber A B n).card := by
    by_contra hn
    have hc : (fiber A B n).card ≤ 1 := by omega
    rw [sum_eq_single_of_mem (a,b) hm
      (fun _ hp hne => (hne (card_le_one_iff.mp hc hp hm)).elim)] at hsum
    exact hlt.ne hsum
  have heq := eq_of_subset_of_card_le hsub (card_le_two.trans htwo)
  have hne : (i,B.base) ≠ (A.base,j) := by
    intro he
    simp [heq,he] at htwo
  have hi := ((mem_fiber A B).mp (show (i,B.base) ∈ fiber A B n by simp [heq])).1
  have hj := ((mem_fiber A B).mp (show (A.base,j) ∈ fiber A B n by simp [heq])).2.1
  rw [heq,sum_pair hne] at hsum
  simp only [Die.x_base,mul_one,one_mul] at hsum
  exact ⟨i,hi,j,hj,by omega,by linarith [B.x_pos hj],by linarith [A.x_pos hi],hsum,hA,hB⟩

end Letac
