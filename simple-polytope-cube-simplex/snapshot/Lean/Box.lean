import Geometry
import Mathlib.Data.Set.Function

namespace Kalai.Cell
open Finset

variable {P : Cell} {r y i : ℕ}

/-- The two Boolean values of a coordinate specify its two facets. -/
def boxFacet (P : Cell) (y : ℕ) (p : ℕ × Bool) : ℕ :=
  if p.2 then p.1 else P.lab y p.1

private theorem box_pair (h : P.Valid r) (hb : P.Cube)
    (hy : y ∈ P.V) (hi : i ∈ P.D y) :
    ∀ x ∈ P.V, P.lab y i ∈ P.D x ↔ i ∉ P.D x := by
  obtain ⟨_, _, hp⟩ := hb i (row_sub hy hi)
  rw [comp_label h hy hi hp]
  exact hp

private theorem box_labels (h : P.Valid r) (hb : P.Cube) (hy : y ∈ P.V)
    (j : ℕ) (hj : j ∈ P.L) : ∃ i ∈ P.D y, j = i ∨ j = P.lab y i := by
  by_cases hm : j ∈ P.D y
  · exact ⟨j, hm, .inl rfl⟩
  obtain ⟨i, _, hp⟩ := hb j hj
  have hi := (hp y hy).mpr hm
  refine ⟨i, hi, .inr (comp_label h hy hi ?_).symm⟩
  intro x hx
  rw [hp x hx, not_not]

/-- Pivot once at each coordinate in T, starting at the reference vertex y.
Other coordinates keep their previous values. -/
private theorem box_reach (h : P.Valid r) (hb : P.Cube) (hy : y ∈ P.V)
    (T : Finset ℕ) (ht : T ⊆ P.D y) :
    ∃ x ∈ P.V, ∀ i ∈ P.D y, i ∈ P.D x ↔ i ∉ T := by
  induction T using Finset.induction_on with
  | empty => exact ⟨y, hy, fun _ hi => by simp [hi]⟩
  | @insert i T hn ih =>
    obtain ⟨hi, hs⟩ := insert_subset_iff.mp ht
    obtain ⟨x, hx, hxt⟩ := ih hs
    have hix := (hxt i hi).mpr hn
    obtain ⟨_, hg, hr⟩ := h.step x hx i hix
    have hlab := comp_label h hx hix (box_pair h hb hy hi)
    refine ⟨_, hg, ?_⟩
    intro j hj
    have hne : j ≠ P.lab y i := fun e => (h.step y hy i hi).1 (e ▸ hj)
    rw [hr, hlab]
    simp [hne, hxt j hj]

private theorem box_vertices (h : P.Valid r) (hb : P.Cube) (hy : y ∈ P.V) :
    Set.BijOn (fun x => P.D x ∩ P.D y) ↑P.V ↑(P.D y).powerset := by
  constructor
  · intro x _
    exact mem_powerset.mpr inter_subset_right
  constructor
  · intro x hx z hz he
    change P.D x ∩ P.D y = P.D z ∩ P.D y at he
    have heq (i : ℕ) (hi : i ∈ P.D y) : i ∈ P.D x ↔ i ∈ P.D z := by
      simpa [hi] using Finset.ext_iff.mp he i
    apply h.inj hx hz
    ext j
    by_cases hj : j ∈ P.L
    · obtain ⟨i, hi, rfl | rfl⟩ := box_labels h hb hy j hj
      · exact heq _ hi
      · rw [box_pair h hb hy hi x hx, box_pair h hb hy hi z hz, heq i hi]
    · exact iff_of_false (fun hm => hj (row_sub hx hm)) (fun hm => hj (row_sub hz hm))
  · intro S hs
    have hsub : S ⊆ P.D y := mem_powerset.mp hs
    obtain ⟨x, hx, hp⟩ := box_reach h hb hy (P.D y \ S) sdiff_subset
    refine ⟨x, hx, ?_⟩
    change P.D x ∩ P.D y = S
    ext i
    by_cases hi : i ∈ P.D y
    · simp [hi, hp i hi]
    · simp [hi, show i ∉ S from fun hm => hi (hsub hm)]

private theorem box_facets (h : P.Valid r) (hb : P.Cube) (hy : y ∈ P.V) :
    Set.BijOn (P.boxFacet y) {p | p.1 ∈ P.D y} ↑P.L := by
  constructor
  · rintro ⟨i, b⟩ hi
    change i ∈ P.D y at hi
    cases b with
    | false =>
      obtain ⟨_, hg, hr⟩ := h.step y hy i hi
      exact row_sub hg (hr.symm ▸ mem_insert_self _ _)
    | true => exact row_sub hy hi
  constructor
  · rintro ⟨i, b⟩ hi ⟨j, d⟩ hj
    change i ∈ P.D y at hi
    change j ∈ P.D y at hj
    cases b <;> cases d <;> simp [boxFacet]
    · intro he
      by_contra hne
      obtain ⟨_, hg, hr⟩ := h.step y hy j hj
      have hm : P.lab y i ∈ P.D (P.go y j) := by
        rw [he, hr]
        exact mem_insert_self _ _
      apply (box_pair h hb hy hi _ hg).mp hm
      rw [hr]
      exact mem_insert_of_mem (mem_erase.mpr ⟨hne, hi⟩)
    · exact fun e => (h.step y hy i hi).1 (e.symm ▸ hj)
    · exact fun e => (h.step y hy j hj).1 (e ▸ hi)
  · intro j hj
    obtain ⟨i, hi, he | he⟩ := box_labels h hb hy j hj
    · exact ⟨(i, true), hi, he.symm⟩
    · exact ⟨(i, false), hi, he.symm⟩

/-- The complementary-facet criterion recovers the full cube incidence matrix.
Coordinates are indexed by the r facets through any chosen reference vertex. -/
theorem cube_representation (h : P.Valid r) (hb : P.Cube) (hy : y ∈ P.V) :
    (P.D y).card = r ∧
    Set.BijOn (fun x => P.D x ∩ P.D y) ↑P.V ↑(P.D y).powerset ∧
    Set.BijOn (P.boxFacet y) {p | p.1 ∈ P.D y} ↑P.L ∧
    ∀ x ∈ P.V, ∀ i ∈ P.D y, ∀ b : Bool,
      P.boxFacet y (i, b) ∈ P.D x ↔ (i ∈ P.D x ∩ P.D y ↔ b = true) := by
  refine ⟨h.rank y hy, box_vertices h hb hy, box_facets h hb hy, ?_⟩
  intro x hx i hi b
  cases b <;> simp [boxFacet, hi, box_pair h hb hy hi x hx]

end Kalai.Cell
