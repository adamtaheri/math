/-
Stable pairs correspond one to one with initial occurrences and changes.
Written and checked by OpenAI Codex, under the author’s direction.
-/
import Lattice
namespace MarriageChain
variable {n : Nat} {P : Profile n}

def Entry (C : Chain P) (i : Fin n) (k : Nat) : Prop :=
  k ≤ C.len ∧ (k = 0 ∨ ∃ t, k = t+1 ∧ Changed C t i)

theorem entry_exists (C : Chain P) (i : Fin n) (k : Nat) (hk : k ≤ C.len) :
    ∃ t, Entry C i t ∧ C.atIndex t i = C.atIndex k i := by
  induction k with
  | zero => exact ⟨0,⟨hk,Or.inl rfl⟩,rfl⟩
  | succ k ih =>
    by_cases h : rank P (C.atIndex k) i < rank P (C.atIndex (k+1)) i
    · exact ⟨k+1,⟨hk,Or.inr ⟨k,rfl,h⟩⟩,rfl⟩
    · have le := C.ordered k (k+1) (by omega) hk i
      obtain ⟨t,ht,e⟩ := ih (by omega)
      exact ⟨t,ht,e.trans (P.strictM i _ _ (Nat.le_antisymm le (Nat.le_of_not_lt h)))⟩

theorem entry_new (C : Chain P) (i : Fin n) {j k : Nat}
    (hk : Entry C i k) (earlier : j < k) : C.atIndex j i ≠ C.atIndex k i := by
  rcases hk with ⟨h,rfl|⟨t,rfl,d⟩⟩
  · omega
  have le := C.ordered j t (by omega) (by omega) i
  have lt := Nat.lt_of_le_of_lt le d
  intro e
  unfold rank at lt
  rw [e] at lt
  exact Nat.lt_irrefl _ lt

theorem pair_cost (C : Chain P) (i w : Fin n) :
    (∃ x, Stable P x ∧ x i = w) ↔
    ∃ k, Entry C i k ∧ C.atIndex k i = w ∧
      ∀ j, Entry C i j → C.atIndex j i = w → j = k := by
  rw [stable_pair_iff (lattice P) C i w]
  constructor
  · rintro ⟨r,hr,e⟩
    obtain ⟨k,hk,h⟩ := entry_exists C i r hr
    refine ⟨k,hk,h.trans e,?_⟩
    intro j hj eq
    have same := eq.trans (h.trans e).symm
    have a : ¬ j < k := fun lt => entry_new C i hk lt same
    have b : ¬ k < j := fun lt => entry_new C i hj lt same.symm
    omega
  · rintro ⟨k,hk,e,_⟩
    exact ⟨k,hk.1,e⟩

#print axioms pair_cost
end MarriageChain
