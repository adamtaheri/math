import LowerUnified
import Root
namespace MarriageChain.Nine

def IsMaximum (m : Nat) : Prop :=
  Upper m ∧ ∃ P : Profile 9, Enumerates (Stable P) m

theorem minimum_of_upper (m : Nat) (bound : Upper m) : 420 ≤ m := by
  obtain ⟨P,p,stable,distinct⟩ := witness420
  exact bound P 420 p stable distinct

/-- The remaining calculations are premises, not axioms. -/
theorem exact_if_checked (low : ∀ t, t ≤ 70 → WalkBound t 420)
    (at80 : WalkBound 71 420) (at81 : WalkBound 72 420) : IsMaximum 420 := by
  obtain ⟨P,p,stable,distinct⟩ := witness420
  obtain ⟨a,enum,le⟩ := all_profiles low at80 at81 P
  have ge : 420 ≤ a := by
    obtain ⟨g,_,ginj,all⟩ := enum
    let f (i : Fin 420) := Classical.choose (all _ (stable i))
    have h (i) : g (f i) = p i := Classical.choose_spec (all _ (stable i))
    exact fin_size_bound f (fun i j e => distinct i j ((h i).symm.trans ((congrArg g e).trans (h j))))
  have eq : a = 420 := by omega
  exact ⟨upper420 low at80 at81,P,eq ▸ enum⟩

#print axioms minimum_of_upper
#print axioms exact_if_checked
end MarriageChain.Nine
