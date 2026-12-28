import CenterRow

open Finset
noncomputable section
namespace Equi

abbrev Plane := ℝ × ℝ

def hits (A B C : Finset Plane) := (A ×ˢ B).filter fun p => p.1+p.2 ∈ C

def fiber (A : Finset Plane) (x : ℝ) :=
  (A.filter fun p => p.1=x).image Prod.snd

def compress (A : Finset Plane) :=
  (A.image Prod.fst).biUnion fun x => (row (fiber A x).card).image fun y => (x,y)

theorem mem_fiber (A : Finset Plane) (x y : ℝ) :
    y ∈ fiber A x ↔ (x,y) ∈ A := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hab,eq⟩ := mem_filter.mp hp
    change a = x at eq
    subst a
    exact hab
  · intro h
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem mem_compress (A : Finset Plane) (x y : ℝ) :
    (x,y) ∈ compress A ↔ x ∈ A.image Prod.fst ∧ y ∈ row (fiber A x).card := by
  constructor
  · intro h
    obtain ⟨a,ha,p⟩ := mem_biUnion.mp h
    obtain ⟨b,hb,e⟩ := mem_image.mp p
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨ha,hb⟩
  · rintro ⟨ha,hb⟩
    exact mem_biUnion.mpr ⟨x,ha,mem_image.mpr ⟨y,hb,rfl⟩⟩

theorem fiber_compress (A : Finset Plane) {x : ℝ} (hx : x ∈ A.image Prod.fst) :
    fiber (compress A) x = row (fiber A x).card := by
  ext y
  rw [mem_fiber,mem_compress,and_iff_right hx]

theorem image_fst_compress (A : Finset Plane) :
    (compress A).image Prod.fst = A.image Prod.fst := by
  ext x
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp h
    exact ((mem_compress A a b).mp hp).1
  · intro h
    have zero : (0:ℝ) ∈ row (fiber A x).card :=
      (mem_row _ _).mpr ⟨0,by simp,by simp⟩
    exact mem_image.mpr ⟨(x,0),(mem_compress A x 0).mpr ⟨h,zero⟩,rfl⟩

theorem card_eq_sum_fiber (A : Finset Plane) :
    A.card = ∑ x ∈ A.image Prod.fst, (fiber A x).card := by
  have cover : (A : Set Plane).MapsTo Prod.fst (A.image Prod.fst) :=
    fun _ hp => mem_image_of_mem Prod.fst hp
  refine (card_eq_sum_card_fiberwise cover).trans (sum_congr rfl ?_)
  intro x _
  symm
  apply card_image_of_injOn
  intro p hp q hq e
  exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) e

/-- Rounding a nonempty vertical fiber to the next odd length costs
at most one new point at each occupied first coordinate. -/
theorem compress_le (A : Finset Plane) :
    (compress A).card ≤ A.card + (A.image Prod.fst).card := by
  unfold compress
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ x ∈ A.image Prod.fst, ((fiber A x).card + 1) :=
      sum_le_sum fun _ _ => card_image_le.trans (row_le _)
    _ = A.card + (A.image Prod.fst).card := by
      rw [sum_add_distrib,← card_eq_sum_fiber]
      simp

/-- Once the two first coordinates are fixed, the second coordinates
must sum into the corresponding fiber of the target set. -/
theorem hits_fiber_sum (A B C : Finset Plane) :
    (hits A B C).card =
      ∑ p ∈ Triangles.pairs (A.image Prod.fst) (B.image Prod.fst) (C.image Prod.fst),
        (Triangles.pairs (fiber A p.1) (fiber B p.2) (fiber C (p.1+p.2))).card := by
  have cover : (hits A B C : Set (Plane × Plane)).MapsTo
      (fun q => (q.1.1,q.2.1))
      (Triangles.pairs (A.image Prod.fst) (B.image Prod.fst) (C.image Prod.fst)) := by
    intro q hq
    obtain ⟨h,hc⟩ := mem_filter.mp hq
    obtain ⟨ha,hb⟩ := mem_product.mp h
    have ma : q.1.1 ∈ A.image Prod.fst := mem_image_of_mem Prod.fst ha
    have mb : q.2.1 ∈ B.image Prod.fst := mem_image_of_mem Prod.fst hb
    have mc : (q.1+q.2).1 ∈ C.image Prod.fst := mem_image_of_mem Prod.fst hc
    change (q.1.1,q.2.1) ∈ Triangles.pairs _ _ _
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ma,mb⟩,mc⟩
  refine (card_eq_sum_card_fiberwise cover).trans (sum_congr rfl ?_)
  rintro ⟨x,y⟩ _
  refine card_bij' (fun q _ => (q.1.2,q.2.2)) (fun z _ => ((x,z.1),(y,z.2))) ?_ ?_ ?_ ?_
  · rintro ⟨⟨a,u⟩,⟨b,v⟩⟩ h
    obtain ⟨hp,eq⟩ := mem_filter.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨pairs,hc⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp pairs
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨(mem_fiber _ _ _).mpr ha,(mem_fiber _ _ _).mpr hb⟩,(mem_fiber _ _ _).mpr hc⟩
  · rintro ⟨u,v⟩ h
    obtain ⟨pairs,hc⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp pairs
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨(mem_fiber _ _ _).mp ha,(mem_fiber _ _ _).mp hb⟩,(mem_fiber _ _ _).mp hc⟩,rfl⟩
  · rintro ⟨⟨a,u⟩,⟨b,v⟩⟩ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_filter.mp h).2
    rfl
  · intro z _
    rfl

/-- Sum the row inequalities over occupied outer triples, so an empty
target fiber never introduces a spurious centered row. -/
theorem compress_hits (A B C : Finset Plane) :
    (hits A B C).card ≤ (hits (compress A) (compress B) (compress C)).card := by
  rw [hits_fiber_sum,hits_fiber_sum,image_fst_compress,image_fst_compress,image_fst_compress]
  apply sum_le_sum
  intro p hp
  obtain ⟨pairs,hc⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp pairs
  rw [fiber_compress A ha,fiber_compress B hb,fiber_compress C hc]
  exact row_triples _ _ _

#print axioms compress_le
#print axioms compress_hits
end Equi
