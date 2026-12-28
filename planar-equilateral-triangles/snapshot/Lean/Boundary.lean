import Compress
import Tile

/-! A finite lattice boundary bound. A signed unit shift in one axis
creates at most one new site per nonempty transverse fiber. -/
open Finset
noncomputable section
namespace Equi
namespace Boundary

private def moved (S : Finset Plane) (d : Plane) :=
  S.image fun p => p+d

/-- Within an absolute-value down-set, two points leaving a fixed
fiber under the same unit shift have to coincide. -/
private lemma endpoint {P : ℤ → Prop}
    (down : ∀ x, P x → ∀ y : ℤ, y.natAbs ≤ x.natAbs → P y)
    {i : ℤ} (hi : i.natAbs ≤ 1) {a b : ℤ}
    (ha : P a) (hb : P b) (na : ¬P (a+i)) (nb : ¬P (b+i)) : a = b := by
  have t₁ : a.natAbs < (a+i).natAbs := lt_of_not_ge fun t => na (down a ha _ t)
  have t₂ : a.natAbs < (b+i).natAbs := lt_of_not_ge fun t => nb (down a ha _ t)
  have t₃ : b.natAbs < (a+i).natAbs := lt_of_not_ge fun t => na (down b hb _ t)
  have t₄ : b.natAbs < (b+i).natAbs := lt_of_not_ge fun t => nb (down b hb _ t)
  omega

/-- The same injection works for either choice of transverse coordinate. -/
private lemma one_axis (S : Finset Plane) (f : ℤ → ℤ → Plane) (proj : Plane → ℝ)
    (int : ∀ p ∈ S, ∃ x y : ℤ, p = f x y)
    (coord : ∀ x y, proj (f x y) = y)
    (down : ∀ x y, f x y ∈ S → ∀ x' : ℤ, x'.natAbs ≤ x.natAbs → f x' y ∈ S)
    (d : Plane) (i : ℤ) (hi : i.natAbs ≤ 1)
    (tr : ∀ x y, f x y + d = f (x+i) y) :
    (moved S d \ S).card ≤ (S.image proj).card := by
  have elem : ∀ q ∈ moved S d \ S,
      ∃ x y : ℤ, f x y ∈ S ∧ f (x+i) y ∉ S ∧ q = f (x+i) y := by
    intro q hq
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    obtain ⟨x,y,rfl⟩ := int p hp
    rw [tr] at hn ⊢
    exact ⟨x,y,hp,hn,rfl⟩
  apply card_le_card_of_injOn proj
  · intro p hp
    obtain ⟨x,y,h,_,rfl⟩ := elem p hp
    rw [coord]
    exact mem_image.mpr ⟨f x y,h,coord x y⟩
  · intro p hp q hq eq
    obtain ⟨a,y,ha,na,rfl⟩ := elem p hp
    obtain ⟨b,w,hb,nb,rfl⟩ := elem q hq
    rw [coord,coord] at eq
    obtain rfl : y = w := Int.cast_injective eq
    have same := endpoint (P := fun x => f x y ∈ S)
      (fun x => down x y) hi ha hb na nb
    rw [same]

/-- Split a displacement into two moves and charge the first exit. -/
private lemma split_shift (S : Finset Plane) (d e : Plane) :
    (moved S (d+e) \ S).card ≤ (moved S d \ S).card + (moved S e \ S).card := by
  have sub : moved S (d+e) \ S ⊆ moved (moved S d \ S) e ∪ (moved S e \ S) := by
    intro q hq
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    rw [← add_assoc] at hn ⊢
    by_cases h : p+d ∈ S
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image.mpr ⟨p+d,h,rfl⟩,hn⟩)
    · exact mem_union_left _ (mem_image.mpr
        ⟨p+d,mem_sdiff.mpr ⟨mem_image.mpr ⟨p,hp,rfl⟩,h⟩,rfl⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le le_rfl))

private lemma shift_bound {S : Finset Plane} (hi : Grid2.Integral S)
    (hd : ∀ x y : ℤ, ((x:ℝ),(y:ℝ)) ∈ S → ∀ x' y' : ℤ,
      x'.natAbs ≤ x.natAbs → y'.natAbs ≤ y.natAbs → ((x':ℝ),(y':ℝ)) ∈ S)
    (i j : ℤ) (ih : i.natAbs ≤ 1) (jh : j.natAbs ≤ 1) :
    (moved S ((i:ℝ),(j:ℝ)) \ S).card ≤
      (S.image Prod.snd).card + (S.image Prod.fst).card := by
  have x : (moved S ((i:ℝ),0) \ S).card ≤ (S.image Prod.snd).card := by
    refine one_axis S (fun x y => (x,y)) Prod.snd ?_ (fun _ _ => rfl) ?_ _ i ih ?_
    · intro p hp
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hi p hp
      exact ⟨a,b,Prod.ext ha hb⟩
    · exact fun a b h c hc => hd a b h c b hc le_rfl
    · intro a b
      ext <;> simp
  have y : (moved S (0,(j:ℝ)) \ S).card ≤ (S.image Prod.fst).card := by
    refine one_axis S (fun x y => (y,x)) Prod.fst ?_ (fun _ _ => rfl) ?_ _ j jh ?_
    · intro p hp
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hi p hp
      exact ⟨b,a,Prod.ext ha hb⟩
    · exact fun a b h c hc => hd b a h b c le_rfl hc
    · intro a b
      ext <;> simp
  have t := (split_shift S ((i:ℝ),0) (0,(j:ℝ))).trans (Nat.add_le_add x y)
  simpa [Prod.mk_add_mk] using t

end Boundary
open Boundary

/-- The union of all nine translates adds at most 9(u+v) points. -/
theorem boundary_tight {S : Finset Plane} {u v : ℕ} (hi : Grid2.Integral S)
    (hd : ∀ x y : ℤ, ((x:ℝ),(y:ℝ)) ∈ S → ∀ x' y' : ℤ,
      x'.natAbs ≤ x.natAbs → y'.natAbs ≤ y.natAbs → ((x':ℝ),(y':ℝ)) ∈ S)
    (hx : (S.image Prod.fst).card ≤ u) (hy : (S.image Prod.snd).card ≤ v) :
    ∃ T, Grid2.Integral T ∧ Grid2.Enlarges S T ∧ T.card ≤ S.card + 9*(u+v) := by
  let I : Finset ℤ := Icc (-1) 1
  let F : ℤ × ℤ → Finset Plane := fun d => moved S ((d.1:ℝ),(d.2:ℝ)) \ S
  let U := (I ×ˢ I).biUnion F
  refine ⟨S ∪ U,?_,?_,?_⟩
  · intro q hq
    rcases mem_union.mp hq with h|h
    · exact hi q h
    obtain ⟨d,_,hd'⟩ := mem_biUnion.mp h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_sdiff.mp hd').1
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hi p hp
    exact ⟨⟨a+d.1,by simp [ha]⟩,⟨b+d.2,by simp [hb]⟩⟩
  · intro p hp i j ih jh
    by_cases h : p + ((i:ℝ),(j:ℝ)) ∈ S
    · exact mem_union_left _ h
    apply mem_union_right
    have im : i ∈ I := mem_Icc.mpr (by omega)
    have jm : j ∈ I := mem_Icc.mpr (by omega)
    exact mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨im,jm⟩,
      mem_sdiff.mpr ⟨mem_image.mpr ⟨p,hp,rfl⟩,h⟩⟩
  · refine (card_union_le S U).trans (Nat.add_le_add le_rfl ?_)
    have eq : I.card = 3 := by unfold I; rw [Int.card_Icc]; decide
    calc
      U.card ≤ ∑ d ∈ I ×ˢ I, (F d).card := card_biUnion_le
      _ ≤ ∑ _ ∈ I ×ˢ I, (u+v) := by
        apply sum_le_sum
        intro d h
        obtain ⟨h₁,h₂⟩ := mem_product.mp h
        have t₁ := mem_Icc.mp h₁
        have t₂ := mem_Icc.mp h₂
        exact (shift_bound hi hd d.1 d.2 (by omega) (by omega)).trans (by omega)
      _ = 9*(u+v) := by rw [sum_const,card_product,eq,smul_eq_mul]

theorem boundary {S : Finset Plane} {u v : ℕ} (hi : Grid2.Integral S)
    (hd : ∀ x y : ℤ, ((x:ℝ),(y:ℝ)) ∈ S → ∀ x' y' : ℤ,
      x'.natAbs ≤ x.natAbs → y'.natAbs ≤ y.natAbs → ((x':ℝ),(y':ℝ)) ∈ S)
    (hx : (S.image Prod.fst).card ≤ u) (hy : (S.image Prod.snd).card ≤ v) :
    ∃ T, Grid2.Integral T ∧ Grid2.Enlarges S T ∧ T.card ≤ S.card + 12*(u+v+1) := by
  obtain ⟨T,ht,enlarges,bound⟩ := boundary_tight hi hd hx hy
  exact ⟨T,ht,enlarges,by omega⟩

#print axioms boundary_tight
#print axioms boundary
end Equi
