module
public import Letac.Divisibility

/-! A block of labels may be treated separately when its sums have no
representation using any label outside the block. -/
@[expose] public section
noncomputable section
namespace Letac
open Finset

def Die.part (A : Die) (I : Finset ℤ) (hne : I.Nonempty) (hi : I ⊆ A.s) : Die :=
  ⟨I, hne, A.w, fun i h => A.pos i (hi h)⟩

def Isolated (A B : Die) (I : Finset ℤ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ B.s, ∀ k ∈ A.s, ∀ l ∈ B.s, i+j=k+l → k ∈ I

variable {A B : Die}

private theorem fiber_part (I : Finset ℤ) (hne : I.Nonempty) (hi : I ⊆ A.s)
    (his : Isolated A B I) {i j : ℤ} (hi' : i ∈ I) (hj : j ∈ B.s) :
    fiber (A.part I hne hi) B (i+j) = fiber A B (i+j) := by
  ext ⟨k,l⟩
  rw [mem_fiber,mem_fiber]
  exact ⟨fun ⟨hk,hl,he⟩ => ⟨hi hk,hl,he⟩,
    fun ⟨hk,hl,he⟩ => ⟨his i hi' j hj k hk l hl he.symm,hl,he⟩⟩

/-- Isolation preserves all masses on the retained part of the sumset. -/
theorem Flat.part (h : Flat A B) (I : Finset ℤ) (hne : I.Nonempty) (hi : I ⊆ A.s)
    (his : Isolated A B I) : Flat (A.part I hne hi) B := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun i hi' j hj => ?_⟩
  unfold mass
  rw [fiber_part I hne hi his hi' hj]
  exact hc i (hi hi') j hj

/-- At the least sum in an isolated part the unique pair already has
full normalized mass. The local maximum thus equals the global one. -/
theorem Flat.part_maxima (h : Flat A B) (I : Finset ℤ) (hne : I.Nonempty)
    (hi : I ⊆ A.s) (his : Isolated A B I) :
    (A.part I hne hi).maxima = I ∩ A.maxima := by
  let P := A.part I hne hi
  have hb : P.base ∈ I := P.base_mem
  have hf : fiber A B (P.base+B.base) = {(P.base,B.base)} := by
    rw [← fiber_part I hne hi his hb B.base_mem]
    change fiber P B _ = _
    ext ⟨k,l⟩
    rw [mem_fiber,mem_singleton]
    constructor
    · rintro ⟨hk,hl,he⟩
      have := P.le_label hk
      have := B.le_label hl
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    · rintro he
      cases he
      exact ⟨P.base_mem,B.base_mem,rfl⟩
  have hfull : A.x P.base = 1 := by
    have hh := h.normalize P.base (hi hb) B.base B.base_mem
    rwa [hf,sum_singleton,B.x_base,mul_one] at hh
  have hm : P.base ∈ A.maxima := by
    rw [h.maxima_eq]
    exact Die.mem_units.mpr ⟨hi hb,hfull⟩
  ext i
  rw [Die.maxima,mem_filter,mem_inter,Die.maxima,mem_filter]
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨h1,hi h1,fun j hj => ?_⟩
    exact ((mem_filter.mp hm).2 _ hj).trans (h2 _ hb)
  · exact fun ⟨h1,_,h2⟩ => ⟨h1,fun j hj => h2 _ (hi hj)⟩

/-- For a die confined to one residue class it suffices to retain one
residue class of its partner, even if the latter has many classes. -/
theorem Flat.slice (h : Flat A B) (c g : ℤ) (ha : ∀ i ∈ A.s, g ∣ i-c) :
    ∃ T : Die, Flat A T ∧ ∀ j ∈ T.s, g ∣ j-B.base := by
  let I := B.s.filter fun j => g ∣ j-B.base
  have hne : I.Nonempty := ⟨B.base,mem_filter.mpr ⟨B.base_mem,by simp⟩⟩
  have hi : I ⊆ B.s := filter_subset _ _
  have his : Isolated B A I := by
    intro i hi' j hj k hk l hl he
    refine mem_filter.mpr ⟨hk,?_⟩
    rw [show k-B.base = (i-B.base)+((j-c)-(l-c)) by omega]
    exact dvd_add (mem_filter.mp hi').2 (dvd_sub (ha j hj) (ha l hl))
  exact ⟨B.part I hne hi,(h.swap.part I hne hi his).swap,fun _ hj => (mem_filter.mp hj).2⟩

end Letac
