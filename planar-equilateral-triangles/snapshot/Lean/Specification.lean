import Comparison

/-! Sanity checks for the extremal equilateral count.

A competing description uses all unordered subsets and the requirement
that every pair of different vertices have the same positive distance.
A second check proves that the real supremum is attained for every n.
The oriented count uses the exact three-to-one and diagonal count
proved in Multiplicity. -/

open Finset
open scoped Classical
noncomputable section
namespace Equi

/-- An unordered set of three vertices with one common positive distance. -/
def equilateralTriple (X : Finset ℂ) : Prop :=
  X.card = 3 ∧ ∃ r : ℝ, 0 < r ∧ ∀ a ∈ X, ∀ b ∈ X, a ≠ b → dist a b = r

/-- Each unordered subset occurs exactly once, independent of any choice
of coordinates or cyclic orientation. -/
def unorderedTriples (P : Finset ℂ) := P.powerset.filter equilateralTriple

theorem mem_triangles_iff {P X : Finset ℂ} :
    X ∈ triangles P ↔ X ⊆ P ∧ equilateralTriple X := by
  constructor
  · intro hx
    obtain ⟨h,a,b,c,rfl,ab,bc⟩ := mem_filter.mp hx
    obtain ⟨sub,size⟩ := mem_powersetCard.mp h
    have ne : a ≠ c := by
      intro e
      subst c
      have dup : ({a,b,a} : Finset ℂ) = {a,b} := by ext; simp; tauto
      rw [dup] at size
      have upper := card_insert_le a ({b} : Finset ℂ)
      rw [card_singleton] at upper
      omega
    refine ⟨sub,size,dist a c,dist_pos.mpr ne,?_⟩
    intro x hx y hy hn
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | exact (hn rfl).elim | rfl | exact ab | exact bc | exact dist_comm _ _
            | exact (dist_comm _ _).trans ab | exact (dist_comm _ _).trans bc
  · rintro ⟨sub,size,r,_,h⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,size⟩,?_⟩
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp size
    have u := h a (by simp) b (by simp) ab
    have v := h a (by simp) c (by simp) ac
    have w := h b (by simp) c (by simp) bc
    exact ⟨a,b,c,rfl,u.trans v.symm,w.trans v.symm⟩

theorem triangles_eq_unordered (P : Finset ℂ) :
    triangles P = unorderedTriples P := by
  ext X
  rw [mem_triangles_iff,unorderedTriples,mem_filter,mem_powerset]

/-- The possible counts form a finite set of real numbers, even though
the competing sets of n points range over a continuous plane. -/
theorem values_finite (n : ℕ) : (values n).Finite := by
  let F := (range (n.choose 3 + 1)).image fun k : ℕ => (k : ℝ)
  refine F.finite_toSet.subset ?_
  rintro x ⟨P,hP,rfl⟩
  have bound : (triangles P).card ≤ n.choose 3 := by
    refine (card_filter_le _ _).trans ?_
    rw [card_powersetCard,hP]
  exact mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le bound),rfl⟩

theorem values_nonempty (n : ℕ) : (values n).Nonempty := by
  let P := (range n).image fun k : ℕ => (k : ℂ)
  have size : P.card = n := by
    unfold P
    rw [card_image_of_injective _ Nat.cast_injective,card_range]
  exact ⟨_,P,size,rfl⟩

theorem maximum_attained (n : ℕ) :
    ∃ P : Finset ℂ, P.card = n ∧ ((triangles P).card : ℝ) = maximum n :=
  (values_nonempty n).csSup_mem (values_finite n)

theorem count_le_maximum (P : Finset ℂ) :
    ((triangles P).card : ℝ) ≤ maximum P.card :=
  le_csSup (values_finite P.card).bddAbove (show ((triangles P).card:ℝ) ∈ values P.card from
    ⟨P,rfl,rfl⟩)

/-- Full specification, including n = 0. The maximum is an attained
integer count of unordered triples and dominates every competitor. -/
theorem maximum_spec (n : ℕ) :
    ∃ P : Finset ℂ, P.card = n ∧ maximum n = ((unorderedTriples P).card : ℝ) ∧
      ∀ Q : Finset ℂ, Q.card = n → (unorderedTriples Q).card ≤ (unorderedTriples P).card := by
  obtain ⟨P,hp,top⟩ := maximum_attained n
  rw [triangles_eq_unordered] at top
  refine ⟨P,hp,top.symm,?_⟩
  intro Q hq
  have h := count_le_maximum Q
  rw [hq,triangles_eq_unordered,←top] at h
  exact Nat.cast_le.mp h

/-- The oriented pair count includes one diagonal for each point,
and precisely three ordered pairs for each unordered triangle. -/
theorem ordered_spec (P : Finset ℂ) :
    ((P ×ˢ P).filter fun p => u*p.1 + v*p.2 ∈ P).card =
      P.card + 3*(unorderedTriples P).card := by
  change (counted P).card = _
  rw [exact_rotation_count,triangles_eq_unordered,add_comm]

/-- The three scaled roles used by the inverse step count the same objects. -/
theorem scaled_spec (P : Finset ℂ) :
    (triples (P.image (u*·)) (P.image (v*·)) (P.image ((-1:ℂ)*·))).card =
      P.card + 3*(unorderedTriples P).card := by
  rw [←scale_count,exact_rotation_count,triangles_eq_unordered,add_comm]

end Equi
end
