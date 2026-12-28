module
public import Letac.AP.Negative

@[expose] public section
noncomputable section
namespace Letac
open Finset

def Raw.flip (W : Raw) (i : ℕ) := W.u W.p - W.u (W.p-i)

namespace AP.Array
variable {W : Raw} {B : Basis W.a} (A : Array W B)

def dual : ℕ → ℤ → ℤ
  | 0 => A.F B.d
  | k+1 => fun n => ∑ i ∈ range (W.p+1), dual k (n-W.flip i)

def G (i : ℕ) := A.dual (B.d-i)

theorem g_end : A.G B.d = A.F B.d := by simp [G,dual]

theorem recursG (i : ℕ) (hi : i < B.d) (n : ℤ) :
    ∑ k ∈ range (W.p+1), A.G (i+1) (n-W.flip k) = A.G i n := by
  unfold G
  conv => rhs; rw [show B.d-i = B.d-(i+1)+1 by omega,dual]

def rev (n : ℤ) := ∑ i ∈ range (B.d+1), B.e i * A.G i (n-i*(W.u W.p-W.t))

end AP.Array
end Letac
