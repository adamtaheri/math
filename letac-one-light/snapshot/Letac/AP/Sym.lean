module
public import Letac.AP.Mirror
public import Letac.AP.RawEnergy
public import Letac.AP.RawOrient

/-!
The symmetry of maximal labels. This is the one-light argument
of twinheterodox (Lemma 5), using forward integer recursions.
-/
public section
noncomputable section
namespace Letac

theorem Raw.symm (W : Raw) : ∀ i ≤ W.p, W.u (W.p-i) = W.u W.p-W.u i := by
  apply W.orient_symmetry
  intro D h
  obtain ⟨B⟩ := AP.basis D
  choose Y hy using AP.coordinates D B
  let A : AP.Array D B := ⟨Y,hy⟩
  exact A.symmetry h.le (AP.deg B) D.diff_zero A.rev_binary

end Letac
