import EqCore
open Finset Complex
open Sq (labels cap)
noncomputable section
namespace Equi
def edge (p : Pair) : Pair := (p.1,(rot p).1)
lemma einj : Function.Injective edge := by
  rintro ⟨a,c⟩ ⟨b,d⟩ he
  change (a,mid a c) = (b,mid b d) at he
  obtain ⟨rfl,h⟩ := Prod.mk.inj he
  exact Prod.ext rfl (mul_left_cancel₀ vne (add_left_cancel h))

def crossing (P V : Finset ℂ) :=
  (counted P).filter fun p => p.1 ∉ V ∧ (rot p).1 ∈ V
def inside (P V : Finset ℂ) :=
  (counted P).filter fun p => p.1 ∉ V ∧ (rot p).1 ∉ V

lemma divide (P V : Finset ℂ) : (counted P).card ≤
    (counted V).card + (inside P V).card + 3*(crossing P V).card := by
  let B := crossing P V
  let C := B.image rot
  let D := C.image rot
  have h : counted P ⊆ counted V ∪ inside P V ∪ B ∪ C ∪ D := by
    intro p hp
    have b (h : p.1 ∉ V ∧ (rot p).1 ∈ V) : p ∈ B := mem_filter.mpr ⟨hp,h⟩
    have c (h : (rot p).1 ∉ V ∧ p.2 ∈ V) : p ∈ D := by
      have t : rot p ∈ B := mem_filter.mpr ⟨rotates hp, by rw [r2]; exact h⟩
      exact mem_image.mpr ⟨_,mem_image_of_mem _ t,r3 p⟩
    have d (h : p.2 ∉ V ∧ p.1 ∈ V) : p ∈ C := by
      have t : rot (rot p) ∈ B := mem_filter.mpr ⟨rotates (rotates hp), by rw [r3,r2]; exact h⟩
      exact mem_image.mpr ⟨_,t,r3 p⟩
    have i (h : p.1 ∉ V ∧ (rot p).1 ∉ V) : p ∈ inside P V := mem_filter.mpr ⟨hp,h⟩
    simp only [mem_union,mem]
    by_cases a0 : p.1 ∈ V
    · by_cases c0 : p.2 ∈ V
      · by_cases b0 : (rot p).1 ∈ V
        · exact .inl (.inl (.inl (.inl ⟨a0,c0,b0⟩)))
        · exact .inr (c ⟨b0,c0⟩)
      · exact .inl (.inr (d ⟨c0,a0⟩))
    · by_cases b0 : (rot p).1 ∈ V
      · exact .inl (.inl (.inr (b ⟨a0,b0⟩)))
      · exact .inl (.inl (.inl (.inr (i ⟨a0,b0⟩))))
  have h1 : C.card ≤ B.card := card_image_le
  have h2 : D.card ≤ C.card := card_image_le
  have h4 := card_le_card h
  have h6 := card_union_le (counted V ∪ inside P V ∪ B ∪ C) D
  have h7 := card_union_le (counted V ∪ inside P V ∪ B) C
  have h8 := card_union_le (counted V ∪ inside P V) B
  have h9 := card_union_le (counted V) (inside P V)
  change _ ≤ _ + 3*B.card
  omega
theorem crossing_le {P V : Finset ℂ} {L : Finset Pair} {f : ℂ → Pair}
    (hf : labels P V L f) {l : ℕ} (hc : ∀ M : Pair, M.1 ≠ 0 → cap V M ≤ l) :
    (crossing P V).card ≤ L.card * P.card * l := by
  let g (p : Pair) : Pair × ℂ := (f p.1,p.2)
  let B := crossing P V
  let S := L ×ˢ P
  have h : ∀ w ∈ S, (B.filter fun p => g p = w).card ≤ l := by
    rintro ⟨M,c⟩ _
    by_cases hm : M.1 = 0
    · have emp : B.filter (fun p => g p = (M,c)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨h,hg⟩ := mem_filter.mp hp
        obtain ⟨ha,ha',_⟩ := mem_filter.mp h
        exact (hf _ (mem.mp ha).1 ha').2.1 ((congrArg Prod.fst (Prod.mk.inj hg).1).trans hm)
      rw [emp,card_empty]
      exact Nat.zero_le _
    refine le_trans ?_ (hc (pick M c) (mul_ne_zero phase hm))
    apply card_le_card_of_injOn (fun p => (rot p).1)
    · intro p hp
      obtain ⟨h,hg⟩ := mem_filter.mp hp
      obtain ⟨ha,ha',hb⟩ := mem_filter.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hg
      exact mem_filter.mpr ⟨hb,push (hf _ (mem.mp ha).1 ha').2.2 _⟩
    · intro p hp q hq he
      have ec : p.2 = q.2 := congrArg (fun w : Pair × ℂ => w.2) ((mem_filter.mp hp).2.trans
        (mem_filter.mp hq).2.symm)
      change mid p.1 p.2 = mid q.1 q.2 at he
      rw [ec] at he
      exact Prod.ext (first_mid he) ec
  have hall : B.filter (fun p => g p ∈ S) = B := by
    apply filter_true_of_mem
    intro p hp
    obtain ⟨ha,ha',_⟩ := mem_filter.mp hp
    exact mem_product.mpr ⟨(hf _ (mem.mp ha).1 ha').1,(mem.mp ha).2.1⟩
  have hs := sum_le_sum h
  rw [sum_card_fiberwise_eq_card_filter,hall,sum_const,smul_eq_mul] at hs
  simpa only [S,card_product] using hs

theorem inside_le {P V : Finset ℂ} {L : Finset Pair} {f : ℂ → Pair}
    (hf : labels P V L f) :
    2 * (inside P V).card ≤ (P \ V).card^2 + 2*(L.card^2*P.card) := by
  let A := P \ V
  let T := inside P V
  let good (p : Pair) := (f (rot p).1).1 = -v * (f p.1).1
  classical
  let G := T.filter good
  let B := T \ G
  have hl (p : Pair) (h : p ∈ T) :
      p.1 ∈ A ∧ (rot p).1 ∈ A ∧ p.2 ∈ P := by
    obtain ⟨h0,h1,h2⟩ := mem_filter.mp h
    obtain ⟨a,c,b⟩ := mem.mp h0
    exact ⟨mem_sdiff.mpr ⟨a,h1⟩,mem_sdiff.mpr ⟨b,h2⟩,c⟩
  have lab (a : ℂ) (ha : a ∈ A) := hf a (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2
  have g : G.card ≤ (follow A f).card := by
    apply card_le_card_of_injOn edge _ einj.injOn
    intro p hp
    obtain ⟨h0,h1⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(hl _ h0).1,(hl _ h0).2.1⟩,h1⟩
  have hq := half A f (fun a ha => (lab a ha).2.1)
  have b : B.card ≤ ((L ×ˢ L) ×ˢ P).card := by
    apply card_le_card_of_injOn (fun p => ((f p.1,f (rot p).1),p.2))
    · intro p hp
      obtain ⟨a,b,c⟩ := hl _ (mem_sdiff.mp hp).1
      exact mem_product.mpr ⟨mem_product.mpr ⟨(lab _ a).1,(lab _ b).1⟩,c⟩
    · intro p hp q hq he
      obtain ⟨ff,ec⟩ := Prod.mk.inj he
      obtain ⟨fa,fb⟩ := Prod.mk.inj ff
      obtain ⟨t,ng⟩ := mem_sdiff.mp hp
      obtain ⟨pa,pb,_⟩ := hl _ t
      obtain ⟨qa,qb,_⟩ := hl _ (mem_sdiff.mp hq).1
      have ne : (f (rot p).1).1 ≠ (pick (f p.1) p.2).1 :=
        fun hh => ng (mem_filter.mpr ⟨t,hh⟩)
      have w : (rot p).1 = (rot q).1 := Sq.unique ne (lab _ pb).2.2
        (push (lab _ pa).2.2 _) (by rw [fb]; exact (lab _ qb).2.2)
        (by rw [fa,ec]; exact push (lab _ qa).2.2 _)
      change mid p.1 p.2 = mid q.1 q.2 at w
      rw [ec] at w
      exact Prod.ext (first_mid w) ec
  rw [card_product,card_product,← pow_two] at b
  have hcard : B.card + G.card = T.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  change 2*T.card ≤ A.card^2 + _
  omega
end Equi
