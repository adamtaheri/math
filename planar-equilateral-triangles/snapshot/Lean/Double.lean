import Compress
import Tile

/-! Two successive coordinate compressions. The coordinate exchange after
the first compression puts the second family of fibers in vertical position. -/

open Finset
noncomputable section
namespace Equi

def twice (S : Finset Plane) := compress ((compress S).image Prod.swap)

def budget (S : Finset Plane) (u v : ℕ) : Prop :=
  (S.image Prod.fst).card ≤ u ∧ ∀ x, (fiber S x).card ≤ v

private theorem mem_exchange (S : Finset Plane) (x y : ℝ) :
    (x,y) ∈ S.image Prod.swap ↔ (y,x) ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hp,eq⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact hp
  · intro h
    exact mem_image.mpr ⟨(y,x),h,rfl⟩

private theorem hits_exchange (A B C : Finset Plane) :
    (hits A B C).card ≤
      (hits (A.image Prod.swap) (B.image Prod.swap) (C.image Prod.swap)).card := by
  apply card_le_card_of_injOn (fun p => (p.1.swap,p.2.swap))
  · intro p hp
    obtain ⟨h,hc⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp h
    have ma : p.1.swap ∈ A.image Prod.swap := mem_image_of_mem Prod.swap ha
    have mb : p.2.swap ∈ B.image Prod.swap := mem_image_of_mem Prod.swap hb
    have mc : (p.1+p.2).swap ∈ C.image Prod.swap := mem_image_of_mem Prod.swap hc
    change (p.1.swap,p.2.swap) ∈ hits _ _ _
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ma,mb⟩,mc⟩
  · intro p _ q _ h
    exact congrArg (fun t : Plane × Plane => (t.1.swap,t.2.swap)) h

theorem twice_hits (A B C : Finset Plane) :
    (hits A B C).card ≤ (hits (twice A) (twice B) (twice C)).card :=
  (compress_hits A B C).trans ((hits_exchange _ _ _).trans (compress_hits _ _ _))

private theorem row_monotone {n m : ℕ} (h : n ≤ m) : row n ⊆ row m := by
  intro x hx
  obtain ⟨i,hi,le⟩ := (mem_row _ _).mp hx
  exact (mem_row _ _).mpr ⟨i,hi,by omega⟩

/-- Every occupied coordinate after the exchange came from a row with
at most v original points. Every new fiber uses only old first coordinates. -/
private theorem exchange_budget {S : Finset Plane} {u v : ℕ} (h : budget S u v) :
    budget ((compress S).image Prod.swap) (v+1) u := by
  constructor
  · refine (card_le_card ?_).trans (row_le v)
    intro x hx
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hx
    have old := (mem_exchange _ a b).mp hp
    exact row_monotone (h.2 b) ((mem_compress _ b a).mp old).2
  · intro x
    refine (card_le_card ?_).trans h.1
    intro y hy
    have old := (mem_exchange _ x y).mp ((mem_fiber _ x y).mp hy)
    exact ((mem_compress _ y x).mp old).1

theorem twice_card {S : Finset Plane} {u v : ℕ} (h : budget S u v) :
    (twice S).card ≤ S.card + u + v + 1 := by
  have size := compress_le S
  have width := h.1
  have height := (exchange_budget h).1
  have exch : ((compress S).image Prod.swap).card ≤ (compress S).card := card_image_le
  unfold twice
  exact (compress_le _).trans (by omega)

theorem twice_budget {S : Finset Plane} {u v : ℕ} (h : budget S u v) :
    budget (twice S) (v+1) (u+1) := by
  have hb := exchange_budget h
  unfold twice
  constructor
  · rw [image_fst_compress]
    exact hb.1
  · intro x
    refine (card_le_card ?_).trans ((row_le _).trans (Nat.add_le_add_right (hb.2 x) 1))
    intro y hy
    exact ((mem_compress _ x y).mp ((mem_fiber _ x y).mp hy)).2

theorem twice_integral (S : Finset Plane) : Grid2.Integral (twice S) := by
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy⟩ := (mem_compress _ x y).mp h
  obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hx
  have old := (mem_exchange _ a b).mp hp
  obtain ⟨i,hi,_⟩ := (mem_row _ _).mp ((mem_compress _ b a).mp old).2
  obtain ⟨j,hj,_⟩ := (mem_row _ _).mp hy
  exact ⟨⟨i,hi.symm⟩,j,hj.symm⟩

private theorem row_inward {x x' : ℤ} {n m : ℕ} (h : (x:ℝ) ∈ row n)
    (small : x'.natAbs ≤ x.natAbs) (wide : n ≤ m) : (x':ℝ) ∈ row m := by
  obtain ⟨i,hi,le⟩ := (mem_row _ _).mp h
  have e : i = x := Int.cast_injective hi
  subst i
  exact (mem_row _ _).mpr ⟨x',rfl,by omega⟩

/-- In the exchanged set the whole fiber at x persists when |x| decreases.
In particular a nonempty fiber stays nonempty before any rounding. -/
private theorem exchange_nested (S : Finset Plane) {x x' : ℤ}
    (hx : x'.natAbs ≤ x.natAbs) :
    fiber ((compress S).image Prod.swap) x ⊆
      fiber ((compress S).image Prod.swap) x' := by
  intro t ht
  rw [mem_fiber,mem_exchange,mem_compress] at ht ⊢
  exact ⟨ht.1,row_inward ht.2 hx le_rfl⟩

theorem twice_down (S : Finset Plane) (x y : ℤ) (h : ((x:ℝ),(y:ℝ)) ∈ twice S)
    (x' y' : ℤ) (hx : x'.natAbs ≤ x.natAbs) (hy : y'.natAbs ≤ y.natAbs) :
    ((x':ℝ),(y':ℝ)) ∈ twice S := by
  let T := (compress S).image Prod.swap
  obtain ⟨px,py⟩ := (mem_compress T x y).mp h
  have nested : fiber T x ⊆ fiber T x' := exchange_nested S hx
  obtain ⟨⟨a,t⟩,hp,eq⟩ := mem_image.mp px
  change a = (x:ℝ) at eq
  subst a
  have old : t ∈ fiber T x := (mem_fiber _ _ _).mpr hp
  have new : ((x':ℝ),t) ∈ T := (mem_fiber _ _ _).mp (nested old)
  exact (mem_compress T x' y').mpr
    ⟨mem_image.mpr ⟨_,new,rfl⟩,row_inward py hy (card_le_card nested)⟩

#print axioms twice_hits
#print axioms twice_card
#print axioms twice_integral
#print axioms twice_budget
#print axioms twice_down
end Equi
