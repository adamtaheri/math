import Cell
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Kalai.Cell
open Finset

/-- The facets common to all vertices of a face are removed from its rows. -/
def face (P : Cell) (s : Finset ℕ) : Cell :=
  { P with V := P.V.filter (fun x => s ⊆ P.D x), D := fun x => P.D x \ s }

/-- Represent each k-face by the set of ambient facets that contain it. -/
def faces (P : Cell) (k : ℕ) : Finset (Finset ℕ) :=
  P.V.biUnion (fun x => ((P.D x).powersetCard k).image (fun t => P.D x \ t))

variable {P : Cell} {r k x : ℕ} {s : Finset ℕ}

@[simp] theorem mem_face : x ∈ (P.face s).V ↔ x ∈ P.V ∧ s ⊆ P.D x :=
  mem_filter

private theorem faceRank (h : P.Valid r) (hs : s ∈ P.faces k) (hx : x ∈ P.V)
    (hxs : s ⊆ P.D x) : (P.D x \ s).card = k := by
  obtain ⟨y, hy, hys⟩ := mem_biUnion.mp hs
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hys
  obtain ⟨hty, hc⟩ := mem_powersetCard.mp ht
  have hk := card_le_card hty
  rw [card_sdiff_of_subset hxs, card_sdiff_of_subset hty, h.rank x hx, h.rank y hy]
  rw [h.rank y hy] at hk
  omega

/-- The restricted incidence rows and pivots still define a valid cell. -/
theorem faceValid (h : P.Valid r) (hs : s ∈ P.faces k) : (P.face s).Valid k := by
  constructor
  · obtain ⟨y, hy, hys⟩ := mem_biUnion.mp hs
    obtain ⟨t, _, rfl⟩ := mem_image.mp hys
    exact ⟨y, mem_face.mpr ⟨hy, sdiff_subset⟩⟩
  · intro x hx
    obtain ⟨hxV, hxs⟩ := mem_face.mp hx
    exact faceRank h hs hxV hxs
  · intro x hx y hy he
    obtain ⟨hxV, hxs⟩ := mem_face.mp hx
    obtain ⟨hyV, hys⟩ := mem_face.mp hy
    apply h.inj hxV hyV
    change P.D x \ s = P.D y \ s at he
    calc
      P.D x = s ∪ (P.D x \ s) := (union_sdiff_of_subset hxs).symm
      _ = _ := by rw [he, union_sdiff_of_subset hys]
  · intro x hx i hi
    obtain ⟨hxV, hxs⟩ := mem_face.mp hx
    obtain ⟨hiD, his⟩ := mem_sdiff.mp hi
    obtain ⟨hl, hy, he⟩ := h.step x hxV i hiD
    refine ⟨fun hm => hl (mem_sdiff.mp hm).1, mem_face.mpr ⟨hy, ?_⟩, ?_⟩
    · change s ⊆ P.D (P.go x i)
      rw [he]
      intro j hj
      have hne : j ≠ i := fun hji => his (hji ▸ hj)
      exact mem_insert_of_mem (mem_erase.mpr ⟨hne, hxs hj⟩)
    · change P.D (P.go x i) \ s = insert (P.lab x i) ((P.D x \ s).erase i)
      have hls : P.lab x i ∉ s := fun hm => hl (hxs hm)
      rw [he, insert_sdiff_of_notMem _ hls]
      congr 1
      ext j
      simp only [mem_erase, mem_sdiff, and_assoc]

/-- Double count incident vertex-face pairs with an arbitrary local weight.
For each vertex the complementary row identifies the k free directions. -/
private theorem flagSum (h : P.Valid r) (k : ℕ) (f : ℕ → Finset ℕ → ℕ) :
    (∑ s ∈ P.faces k, ∑ x ∈ (P.face s).V, f x ((P.face s).D x)) =
    ∑ x ∈ P.V, ∑ t ∈ (P.D x).powersetCard k, f x t := by
  simp only [face, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [← sum_filter]
  refine sum_nbij' (fun s => P.D x \ s) (fun t => P.D x \ t) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hsF, hxs⟩ := mem_filter.mp hs
    exact mem_powersetCard.mpr ⟨sdiff_subset, faceRank h hsF hx hxs⟩
  · intro t ht
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨x, hx, mem_image.mpr ⟨t, ht, rfl⟩⟩, sdiff_subset⟩
  · intro s hs
    exact Finset.sdiff_sdiff_eq_self (mem_filter.mp hs).2
  · intro t ht
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp ht).1
  · intro s _
    rfl

/-- The total weight over k-faces counts weighted k-subsets at each vertex. -/
theorem flags (h : P.Valid r) (k : ℕ) :
    (∑ s ∈ P.faces k, (P.face s).W) =
    ∑ x ∈ P.V, ∑ t ∈ (P.D x).powersetCard k, wt (P.lab x) t :=
  flagSum h k (fun x => wt (P.lab x))

/-- An orientation with one source per k-face counts these faces via outdegrees.
Applying the same theorem to the reverse orientation counts sinks. -/
theorem sourceCount (h : P.Valid r) (k : ℕ) (out : ℕ → Finset ℕ)
    (ho : ∀ x ∈ P.V, out x ⊆ P.D x)
    (hu : ∀ s ∈ P.faces k, ∃! x, x ∈ (P.face s).V ∧ (P.face s).D x ⊆ out x) :
    (∑ x ∈ P.V, (out x).card.choose k) = (P.faces k).card := by
  let f := fun x (t : Finset ℕ) => if t ⊆ out x then (1 : ℕ) else 0
  calc
    _ = ∑ x ∈ P.V, ∑ t ∈ (P.D x).powersetCard k, f x t := by
      apply sum_congr rfl
      intro x hx
      have hf : ((P.D x).powersetCard k).filter (fun t => t ⊆ out x) = (out x).powersetCard k := by
        ext t
        simp only [mem_filter, mem_powersetCard]
        exact ⟨fun ht => ⟨ht.2, ht.1.2⟩, fun ht => ⟨⟨ht.1.trans (ho x hx), ht.2⟩, ht.1⟩⟩
      unfold f
      rw [← sum_filter, hf, sum_const_nat (m := 1) (fun _ _ => rfl), card_powersetCard, Nat.mul_one]
    _ = ∑ s ∈ P.faces k, ∑ x ∈ (P.face s).V, f x ((P.face s).D x) := (flagSum h k f).symm
    _ = _ := by
      suffices he : ∀ s ∈ P.faces k, (∑ x ∈ (P.face s).V, f x ((P.face s).D x)) = 1 by
        rw [sum_const_nat he, Nat.mul_one]
      intro s hs
      obtain ⟨x, hx, huniq⟩ := hu s hs
      have hf : (P.face s).V.filter (fun y => (P.face s).D y ⊆ out y) = {x} := by
        ext y
        rw [mem_filter, mem_singleton]
        exact ⟨huniq y, fun he => he.symm ▸ hx⟩
      unfold f
      rw [← sum_filter, hf, sum_singleton]

end Kalai.Cell
