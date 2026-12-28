import Basic
open Finset Complex
open scoped ComplexConjugate
noncomputable section
namespace Sq
-- A line of phase p and offset b satisfies z = p conjugate(z) + b.
def lies (L : Pair) (z : ℂ) : Prop := z = L.1 * conj z + L.2
instance (L : Pair) (z : ℂ) : Decidable (lies L z) := Classical.propDecidable _
def cap (V : Finset ℂ) (L : Pair) := (V.filter (lies L)).card

lemma unique {L M : Pair} (hn : L.1 ≠ M.1) {x y : ℂ} (a : lies L x)
    (b : lies M x) (c : lies L y) (d : lies M y) : x = y := by
  unfold lies at *
  have h : (L.1-M.1)*(conj x - conj y) = 0 := by
    linear_combination -a + b + c - d
  apply (starRingEnd ℂ).injective
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hn))

end Sq
