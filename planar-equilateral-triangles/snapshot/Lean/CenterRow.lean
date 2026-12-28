import Chains

/-! One-dimensional compression of ordered pairs with prescribed sums. -/
open Finset
noncomputable section
namespace Equi

/-- The centered integer row, with an even length rounded up.
The row at zero is the singleton {0}. -/
def row (n : ℕ) : Finset ℝ :=
  (Finset.Icc (-(↑(n/2) : ℤ)) (↑(n/2) : ℤ)).image Int.cast

theorem mem_row (n : ℕ) (x : ℝ) :
    x ∈ row n ↔ ∃ i : ℤ, (i : ℝ) = x ∧ i.natAbs ≤ n/2 := by
  constructor
  · intro hx
    obtain ⟨i, hi, e⟩ := mem_image.mp hx
    exact ⟨i,e,by have h := mem_Icc.mp hi; omega⟩
  · rintro ⟨i,rfl,hi⟩
    exact mem_image.mpr ⟨i,mem_Icc.mpr (by omega),rfl⟩

theorem row_card (n : ℕ) : (row n).card = 2*(n/2)+1 := by
  unfold row
  rw [card_image_of_injective _ Int.cast_injective, Int.card_Icc]
  omega

theorem row_le (n : ℕ) : (row n).card ≤ n+1 := by
  rw [row_card]
  omega

namespace CenterRow

/-- The rectangle left after j first-row/last-column peels. -/
private def box (r s j : ℕ) : Finset (ℤ × ℤ) :=
  Icc (-(r : ℤ)+j) (r : ℤ) ×ˢ Icc (-(s : ℤ)) ((s : ℤ)-j)

private def hits (r s t j : ℕ) :=
  (box r s j).filter fun p => (p.1+p.2).natAbs ≤ t

private lemma box_card (r s j : ℕ) :
    (box r s j).card = (2*r+1-j)*(2*s+1-j) := by
  rw [box,card_product,Int.card_Icc,Int.card_Icc]
  congr 1 <;> omega

/-- Peel while the two sides are nonempty and the border spans [-t,t]. -/
private def depth (r s t : ℕ) := min (r+s-t) (min (2*r+1) (2*s+1))

/-- Each of these borders contributes all 2t+1 possible sums. -/
private lemma border (r s t j : ℕ) (h : j < depth r s t) :
    (hits r s t (j+1)).card + (2*t+1) ≤ (hits r s t j).card := by
  unfold depth at h
  let F : ℤ → ℤ × ℤ := fun z =>
    if z ≤ -(r : ℤ)+s then (-(r : ℤ)+j,z+r-j)
    else (z-s+j,(s : ℤ)-j)
  have recover (z : ℤ) : (F z).1 + (F z).2 = z := by
    unfold F
    split <;> simp only <;> omega
  have inc : hits r s t (j+1) ⊆ hits r s t j := by
    intro p hp
    simp only [hits, box, mem_filter, mem_product, mem_Icc] at hp ⊢
    omega
  have bound : (Icc (-(t:ℤ)) (t:ℤ)).card ≤
      (hits r s t j \ hits r s t (j+1)).card := by
    apply card_le_card_of_injOn F
    · intro z hz
      have zz := mem_Icc.mp hz
      change F z ∈ hits r s t j \ hits r s t (j+1)
      simp only [F, hits, box, mem_sdiff, mem_filter, mem_product, mem_Icc]
      split <;> simp only <;> omega
    · intro z _ w _ e
      exact (recover z).symm.trans (e ▸ recover w)
  rw [Int.card_Icc,card_sdiff_of_subset inc] at bound
  have mono := card_le_card inc
  omega

/-- After the last peel the entire remaining rectangle is accepted.
The rectangle may be empty if a side is exhausted first. -/
private lemma last_box (r s t : ℕ) :
    hits r s t (depth r s t) = box r s (depth r s t) := by
  apply filter_true_of_mem
  intro p hp
  simp only [box,depth,mem_product,mem_Icc] at hp
  omega

private lemma count_hits (r s t : ℕ) :
    let k := depth r s t
    (2*r+1-k)*(2*s+1-k) + k*(2*t+1) ≤ (hits r s t 0).card := by
  have peel (j : ℕ) (hj : j ≤ depth r s t) :
      (hits r s t j).card + j*(2*t+1) ≤ (hits r s t 0).card := by
    induction j with
    | zero => simp
    | succ j ih =>
      have prev := ih (by omega)
      have step := border r s t j hj
      rw [Nat.succ_mul]
      omega
  have res := peel (depth r s t) le_rfl
  rw [last_box, box_card] at res
  exact res

private lemma row_bound (a b c : ℕ) :
    let k := depth (a/2) (b/2) (c/2)
    (2*(a/2)+1-k)*(2*(b/2)+1-k) + k*(2*(c/2)+1) ≤
      (Triangles.pairs (row a) (row b) (row c)).card := by
  refine (count_hits (a/2) (b/2) (c/2)).trans ?_
  apply card_le_card_of_injOn (fun p : ℤ × ℤ => ((p.1:ℝ),(p.2:ℝ)))
  · intro p hp
    change p ∈ hits (a/2) (b/2) (c/2) 0 at hp
    simp only [hits, box, mem_filter, mem_product, mem_Icc] at hp
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨(mem_row a _).mpr ⟨p.1,rfl,by omega⟩,(mem_row b _).mpr ⟨p.2,rfl,by omega⟩⟩,
      (mem_row c _).mpr ⟨p.1+p.2,Int.cast_add _ _,hp.2⟩⟩
  · intro p _ q _ e
    exact Prod.ext (Int.cast_injective (Prod.mk.inj e).1) (Int.cast_injective (Prod.mk.inj e).2)

end CenterRow
open CenterRow

/-- Centering all three integer rows after rounding even sizes up
does not decrease the number of hits in an arbitrary real sum table. -/
theorem row_triples (A B C : Finset ℝ) :
    (Triangles.pairs A B C).card ≤
      (Triangles.pairs (row A.card) (row B.card) (row C.card)).card := by
  let k := depth (A.card/2) (B.card/2) (C.card/2)
  let l := min k (min A.card B.card)
  have upper := Triangles.chains l A B C (by unfold l; omega) (by unfold l; omega)
  refine upper.trans (le_trans ?_ (row_bound A.card B.card C.card))
  apply Nat.add_le_add
  · by_cases h : l = k
    · rw [h]
      apply Nat.mul_le_mul <;> omega
    · have e : A.card-l = 0 ∨ B.card-l = 0 := by unfold l at *; omega
      rcases e with e|e <;> simp [e]
  · exact Nat.mul_le_mul (min_le_left _ _) (by omega)

#print axioms mem_row
#print axioms row_card
#print axioms row_le
#print axioms row_triples
end Equi
