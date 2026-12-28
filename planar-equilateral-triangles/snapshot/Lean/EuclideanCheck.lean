import ConjectureOne
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Alternate specification over the real Euclidean plane.
The count uses only the three-element subsets and the ambient metric. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace RealPlaneCheck

def count {X : Type} [MetricSpace X] (P : Finset X) : ℕ :=
  ((P.powersetCard 3).filter fun T =>
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → dist x y = r).card

lemma count_map {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (f : X ↪ Y) (iso : Isometry f) (P : Finset X) :
    count (P.map f) = count P := by
  unfold count
  rw [powersetCard_map,filter_map,card_map]
  congr 1
  ext T
  simp only [mem_filter, Function.comp_apply, RelEmbedding.coe_toEmbedding,
    mapEmbedding_apply, forall_mem_map, f.injective.ne_iff, iso.dist_eq]

lemma complex_count (P : Finset ℂ) :
    count P = (Equi.unorderedTriples P).card := by
  unfold count
  congr 1
  ext T
  simp only [mem_filter,mem_powersetCard,Equi.unorderedTriples,mem_powerset,
    Equi.equilateralTriple, and_assoc]

theorem real_plane :
    ∃ E : ℕ → ℕ, (∀ n : ℕ, ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n ∧ count P = E n ∧
      ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), Q.card = n → count Q ≤ E n) ∧
    Tendsto (fun n : ℕ => (E n : ℝ) / (n : ℝ)^2) atTop
      (nhds (1/3 - Real.sqrt 3/(4*Real.pi))) := by
  obtain ⟨E, best, h⟩ := Equi.conjecture_one
  refine ⟨E, ?_, h⟩
  intro n
  obtain ⟨P, size, attain, upper⟩ := best n
  let e := Complex.orthonormalBasisOneI.repr
  refine ⟨P.map e.toEquiv.toEmbedding, by rw [card_map,size], ?_, ?_⟩
  · rw [count_map _ e.isometry,complex_count,attain]
  · intro Q hQ
    have u := upper (Q.map e.symm.toEquiv.toEmbedding) (by rw [card_map,hQ])
    rw [← complex_count,count_map _ e.symm.isometry] at u
    exact u

#print count
#check real_plane
#print axioms real_plane
end RealPlaneCheck
