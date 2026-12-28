import Lines
open Finset Complex
noncomputable section
namespace Sq
def labels (P V : Finset ℂ) (L : Finset Pair) (f : ℂ → Pair) :=
  ∀ a ∈ P, a ∉ V → f a ∈ L ∧ (f a).1 ≠ 0 ∧ lies (f a) a

end Sq
