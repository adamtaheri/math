import Lower420
import ChainIdeals

namespace MarriageChain
/-- Bring Atashbar's profile into the same rank model as the upper reduction. -/
theorem witness420 : ∃ (P : Profile 9) (p : Fin 420 → Matching 9),
    (∀ i, Stable P (p i)) ∧ (∀ i j, p i = p j → i = j) := by
  obtain ⟨m,w,ms,ws,p,ok,dist⟩ := MarriageNine.lower420
  let P : Profile 9 := {
    men := fun i j => (m i j).val
    women := fun i j => (w i j).val
    strictM := fun i j k h => (ms i).1 j k (Fin.ext h)
    strictW := fun i j k h => (ws i).1 j k (Fin.ext h)
  }
  exact ⟨P,p,ok,dist⟩
#print axioms witness420
end MarriageChain
