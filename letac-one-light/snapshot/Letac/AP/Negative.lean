module
public import Letac.AP.Coordinate

@[expose] public section
noncomputable section
namespace Letac.AP.Array
open Finset Basis
variable {W : Raw} {B : Basis W.a} (A : Array W B)

theorem fneg (i : ℕ) (hi : i ≤ B.d) (n : ℤ) (hn : n < 0) : A.F i n = 0 := by
  induction i generalizing n with
  | zero =>
    rw [F,V]
    apply sum_eq_zero
    intro j hj
    have hh : 0 ≤ W.u j := by
      rcases Nat.eq_zero_or_pos j with h|h
      · rw [h,W.u0]
      · simpa [W.u0] using (W.inc h (Nat.le_of_lt_succ (mem_range.mp hj))).le
    exact A.zero (W.neg _ (by omega)) _ B.hd
  | succ i ih =>
    suffices ∀ N : ℕ, ∀ k : ℤ, k+i*W.t < N → k < 0 → A.F (i+1) k = 0 from
      this (n+i*W.t).toNat.succ n (by omega) hn
    intro N
    induction N with
    | zero =>
      intro k hk _
      rw [F]
      exact A.zero (W.neg _ (by omega)) i hi
    | succ N ip =>
      intro k hk hk0
      have h := A.recurs i hi k
      rw [sum_eq_single_of_mem 0 (by simp),W.u0,sub_zero,ih (by omega) k hk0] at h
      · exact h
      · intro j hj hne
        have hh := W.inc (Nat.pos_of_ne_zero hne) (Nat.le_of_lt_succ (mem_range.mp hj))
        rw [W.u0] at hh
        exact ip _ (by omega) (by omega)


end Letac.AP.Array
