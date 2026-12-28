module
public import Letac.AP.Sym

/-! If the units are symmetric, reversal moves just the lighter position
in the integer coordinate expansion. -/
@[expose] public section
noncomputable section
namespace Letac.AP.Array
open Finset
variable {W : Raw} {B : Basis W.a} (A : Array W B)

def J (s n : ℤ) := ∑ i ∈ range (B.d+1), B.e i*A.F i (n-i*s)

theorem binary (s : ℤ) (hs : s+W.t = W.u W.p) (n : ℤ) :
    0 ≤ A.J s n ∧ A.J s n ≤ 1 := by
  have h (i : ℕ) (hi : i ≤ B.d) : A.G i = A.F i := by
    induction hi using Nat.decreasingInduction with
    | self => exact A.g_end
    | of_succ i hi ih =>
      funext j
      rw [←A.recursG i hi, ←A.recurs i hi, ih]
      refine sum_congr rfl fun k hk => ?_
      rw [Raw.flip, W.symm k (Nat.le_of_lt_succ (mem_range.mp hk)), sub_sub_cancel]
  have he : A.rev n = A.J s n := by
    refine sum_congr rfl fun i hi => ?_
    rw [h i (Nat.le_of_lt_succ (mem_range.mp hi)), ←hs, add_sub_cancel_right]
  rw [←he]
  exact A.rev_binary n

end Letac.AP.Array
