import Frontier.Inverse

/-! # Topology of the space of inverse offspring laws -/

noncomputable section
namespace «GL»
open Finset
open scoped Classical

namespace Law
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

abbrev Upper (L : Law I J) := {q : I → ℝ // (∀ i, 1 < q i) ∧ L.pgf q = q}
abbrev Inverses (L : Law I J) := {C : I → (I → ℕ) → ℝ // L.CountConjugate C}

variable [Nonempty I] [Nonempty J] (L : Law I J)
    (h : (Fintype.card J : ℝ) * (1 - L.b) < 1)

include h in
theorem inv_coordinate (C : L.Inverses) (i : I) :
    ((L.inverseEquiv h).symm C).val i = L.b / C.val i 0 ∧ 0 < C.val i 0 := by
  obtain ⟨q,rfl⟩ := (L.inverseEquiv h).surjective C
  rw [Equiv.symm_apply_apply]
  change q.val i = L.b / countMass (L.death q.val) (L.wordMass q.val) i 0 ∧
    0 < countMass (L.death q.val) (L.wordMass q.val) i 0
  rw [countMass_zero, death]
  have hb := L.bpos
  have hi := zero_lt_one.trans (q.property.1 i)
  exact ⟨by field_simp, div_pos hb hi⟩

/-- Coordinatewise convergence of the probabilities corresponds precisely to
convergence of the upper fixed points. -/
def inverseHomeomorph : L.Upper ≃ₜ L.Inverses where
  toEquiv := L.inverseEquiv h
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro i
    apply continuous_pi
    intro n
    change Continuous (fun q : L.Upper => countMass (L.death q.val) (L.wordMass q.val) i n)
    simp_rw [countMass_tilt]
    apply Continuous.div
    · exact continuous_const.mul (continuous_finset_prod _ fun j _ =>
        ((continuous_apply j).comp continuous_subtype_val).pow _)
    · exact (continuous_apply i).comp continuous_subtype_val
    exact fun q => (zero_lt_one.trans (q.property.1 i)).ne'
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro i
    change Continuous (fun C : L.Inverses => ((L.inverseEquiv h).symm C).val i)
    simp_rw [fun C => (L.inv_coordinate h C i).1]
    exact continuous_const.div ((continuous_apply 0).comp ((continuous_apply i).comp
      continuous_subtype_val)) fun C => (L.inv_coordinate h C i).2.ne'

end Law

end «GL»
