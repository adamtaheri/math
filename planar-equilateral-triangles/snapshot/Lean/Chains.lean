import Basic
open Finset
noncomputable section
namespace Triangles
def pairs (A B C : Finset ℝ) := (A ×ˢ B).filter fun p => p.1+p.2 ∈ C

lemma chains (k : ℕ) (A B C : Finset ℝ) (ha : k ≤ A.card) (hb : k ≤ B.card) :
    (pairs A B C).card ≤ (A.card-k)*(B.card-k) + k*C.card := by
  induction k generalizing A B with
  | zero =>
    simpa using (card_filter_le (A ×ˢ B) (fun p => p.1+p.2 ∈ C))
  | succ k ih =>
    have hA : A.Nonempty := card_pos.mp (by omega)
    have hB : B.Nonempty := card_pos.mp (by omega)
    let x := A.min' hA
    let y := B.max' hB
    let S := pairs A B C
    let R := pairs (A.erase x) (B.erase y) C
    have xs : x ∈ A := min'_mem _ _
    have ys : y ∈ B := max'_mem _ _
    have side (p : ℝ × ℝ) (hp : p ∈ S \ R) : p.1 = x ∨ p.2 = y := by
      obtain ⟨t,notR⟩ := mem_sdiff.mp hp
      obtain ⟨u,c⟩ := mem_filter.mp t
      obtain ⟨a,b⟩ := mem_product.mp u
      by_contra! h
      exact notR (mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_erase.mpr ⟨h.1,a⟩,mem_erase.mpr ⟨h.2,b⟩⟩,c⟩)
    have box (p : ℝ × ℝ) (hp : p ∈ S \ R) : x ≤ p.1 ∧ p.2 ≤ y := by
      obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp (mem_sdiff.mp hp).1).1
      exact ⟨min'_le _ _ a,le_max' _ _ b⟩
    have bound : (S \ R).card ≤ C.card := by
      apply card_le_card_of_injOn (fun p => p.1+p.2)
      · intro p hp
        exact (mem_filter.mp (mem_sdiff.mp hp).1).2
      · intro p hp q hq e
        have ⟨p1,p2⟩ := box p hp
        have ⟨q1,q2⟩ := box q hq
        rcases side p hp with h|h <;> rcases side q hq with t|t <;>
          apply Prod.ext <;> linarith
    have e1 : (A.erase x).card = A.card - 1 := card_erase_of_mem xs
    have e2 : (B.erase y).card = B.card - 1 := card_erase_of_mem ys
    have recb := ih (A.erase x) (B.erase y) (by omega) (by omega)
    rw [e1,e2, Nat.sub_sub, Nat.sub_sub, add_comm 1 k] at recb
    have s : S.card ≤ (S \ R).card + R.card := card_le_card_sdiff_add_card
    change S.card ≤ _
    change R.card ≤ _ at recb
    rw [Nat.succ_mul]
    omega

lemma optimize (a b c k t : ℝ) (ht : t ≤ (a-k)*(b-k)+k*c)
    (h : 0 ≤ a+b-c-2*k) (j : a+b-c-2*k ≤ 1) :
    4*t ≤ a*b + a*c + b*c + 1 := by
  have hs : (a+b-c-2*k)^2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c)]

theorem triple (A B C : Finset ℝ) (ha : A.card ≤ C.card) (hb : B.card ≤ C.card) :
    4*(pairs A B C).card ≤ A.card*B.card + A.card*C.card + B.card*C.card + 1 := by
  by_cases h : C.card ≤ A.card+B.card
  · let k := (A.card+B.card-C.card) / 2
    have ka : k ≤ A.card := by unfold k; omega
    have kb : k ≤ B.card := by unfold k; omega
    have lo : C.card + 2*k ≤ A.card + B.card := by unfold k; omega
    have hi : A.card+B.card ≤ C.card+2*k+1 := by unfold k; omega
    have lo' : (C.card:ℝ)+2*k ≤ A.card+B.card := by exact_mod_cast lo
    have hi' : (A.card:ℝ)+B.card ≤ C.card+2*k+1 := by exact_mod_cast hi
    have b : ((pairs A B C).card:ℝ) ≤ ((A.card-k:ℕ):ℝ)*((B.card-k:ℕ):ℝ)+k*(C.card:ℝ) :=
      by exact_mod_cast chains k A B C ka kb
    rw [Nat.cast_sub ka,Nat.cast_sub kb] at b
    have t := optimize _ _ _ _ _ b (by linarith) (by linarith)
    exact_mod_cast t
  · have t := chains 0 A B C (by omega) (by omega)
    simp only [Nat.sub_zero,zero_mul,add_zero] at t
    rcases le_total A.card B.card with l | l <;>
      nlinarith [Nat.mul_le_mul_left A.card (le_of_not_ge h),Nat.mul_le_mul_left B.card
        (le_of_not_ge h)]

def p6 (t : ℚ) : ℚ :=
  t - 6*t^3/3 + 15*t^5/5 - 20*t^7/7 + 15*t^9/9 - 6*t^11/11 + t^13/13
def p8 (t : ℚ) : ℚ :=
  t - 8*t^3/3 + 28*t^5/5 - 56*t^7/7 + 70*t^9/9 - 56*t^11/11 + 28*t^13/13 -
  8*t^15/15 + t^17/17
def capConstant (p : ℚ → ℚ) := 3*(p 1-p (1/2))/(2*p 1)
theorem constants :
    capConstant p6 = 1222563/16777216 ∧ capConstant p6 < 1/12 ∧
    capConstant p8 = 319153335/8589934592 ∧ 2*capConstant p8 < 1/12 := by
  norm_num [capConstant,p6,p8]
end Triangles
