import RieszPlane
import TileLimit
import Specification

/-!
The equilateral limit, with no remaining input hypothesis.  In particular,
the proof below does not use ShaoClosed, ShaoProgressions or PieceInverse.
-/
open Finset Filter
noncomputable section
namespace Equi

theorem tile_comparison : TileComparison := Steiner.tile_of_planar Steiner.planar

theorem line_capture : ShaoLine := by
  simpa only [ShaoLine,ShaoCaps,capValue] using caps_of_tiles tile_comparison

theorem equilateral :
    Tendsto (fun n : ℕ => maximum n / n^2) atTop
      (nhds (1/3 - Real.sqrt 3/(4*Real.pi))) :=
  equilateralLimit line_capture Grid.diskLower

/-- Unordered equilateral triples. This formulation includes existence
and optimality of an actual maximizing set at every size. -/
theorem conjecture_one :
    ∃ E : ℕ → ℕ, (∀ n : ℕ,
      ∃ P : Finset ℂ, P.card = n ∧ (unorderedTriples P).card = E n ∧
        ∀ Q : Finset ℂ, Q.card = n → (unorderedTriples Q).card ≤ E n) ∧
    Tendsto (fun n : ℕ => (E n : ℝ) / (n : ℝ)^2) atTop
      (nhds (1/3 - Real.sqrt 3/(4*Real.pi))) := by
  choose P hp top best using maximum_spec
  refine ⟨fun n => (unorderedTriples (P n)).card,
    fun n => ⟨P n,hp n,rfl,best n⟩,?_⟩
  simpa only [top] using equilateral

#print axioms tile_comparison
#print axioms line_capture
#print axioms equilateral
#print axioms conjecture_one
end Equi

/- The same result, with the objective fully expanded in the statement. -/
open scoped Classical in
theorem equilateral_triangles_in_the_plane :
    ∃ E : ℕ → ℕ, (∀ n : ℕ, ∃ P : Finset ℂ, P.card = n ∧
      (P.powerset.filter (fun T => T.card = 3 ∧
        ∃ r : ℝ, 0 < r ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → dist x y = r)).card = E n ∧
      ∀ Q : Finset ℂ, Q.card = n →
        (Q.powerset.filter (fun T => T.card = 3 ∧
          ∃ r : ℝ, 0 < r ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → dist x y = r)).card ≤ E n) ∧
    Tendsto (fun n : ℕ => (E n : ℝ) / (n : ℝ)^2) atTop
      (nhds (1/3 - Real.sqrt 3/(4*Real.pi))) :=
  by
    have unfold_count (P : Finset ℂ) :
        P.powerset.filter (fun T => T.card = 3 ∧
          ∃ r : ℝ, 0 < r ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → dist x y = r) =
        Equi.unorderedTriples P := by
      ext T
      simp only [Finset.mem_filter,Equi.unorderedTriples,Equi.equilateralTriple]
    simpa only [unfold_count] using Equi.conjecture_one

#print axioms equilateral_triangles_in_the_plane
