module
public import Letac.AP.Compat
public import Letac.AP.Rows

@[expose] public section
noncomputable section
namespace Letac.AP.Array
open Finset Basis
variable {W : Raw} {B : Basis W.a} (A : Array W B)

theorem old (i : ℕ) (hi : i ≤ B.d) (n : ℤ) (hn : n < W.u 1) :
    A.F i n = A.F 0 n := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := A.recurs i hi n
    rw [sum_eq_single_of_mem 0 (by simp),W.u0,sub_zero,ih (by omega)] at h
    · exact h
    · intro j hj hne
      have hh : W.u 1 ≤ W.u j := by
        rcases (show 1 ≤ j by omega).eq_or_lt with h|h
        · rw [h]
        · exact (W.inc h (Nat.le_of_lt_succ (mem_range.mp hj))).le
      exact A.fneg _ hi _ (by omega)

theorem f0 (i : ℕ) (hi : i ≤ B.d) : A.F i 0 = 1 := by
  rw [A.old i hi _ (hr W),← A.old 1 B.hd _ (hr W)]
  simpa [F,unit] using A.one W.b0 0 B.hd

theorem fr (i : ℕ) (hi : i ≤ B.d) : A.F i (W.u 1) = 1-i := by
  have recu (j : ℕ) (hj : j < B.d) :
      A.F j (W.u 1) = A.F (j+1) (W.u 1)+1 := by
    rw [← A.recurs j hj]
    have hs : ({0,1} : Finset ℕ) ⊆ range (W.p+1) := by
      have := W.hp;simp [insert_subset_iff];omega
    rw [← sum_subset hs, sum_pair (by decide),W.u0,sub_zero,sub_self,A.f0 _ hj]
    intro k hk hne
    simp at hne
    have hh := W.inc (show 1 < k by omega) (Nat.le_of_lt_succ (mem_range.mp hk))
    exact A.fneg _ hj _ (by omega)
  induction i with
  | zero =>
    rw [recu 0 B.hd]
    simpa [F] using A.zero (origin W (pos1 W) (by decide)).1 0 B.hd
  | succ i ih =>
    have hh := recu i hi
    rw [ih (by omega)] at hh
    omega

theorem Voff (n : ℤ) (hn : W.b (n-W.t) = 0) : A.F 0 n = C W n := by
  rw [F,A.V0]
  have h : B.coeff (A.Y (n-W.t)) = 0 :=
    sum_eq_zero fun i hi => by rw [A.zero hn i (mem_range.mp hi),mul_zero]
  rw [h,sub_zero]

theorem low (s : ℤ) (hs : W.u 1 < s) (i : ℕ) (hi : i ≤ B.d) (j : ℤ)
    (hj : j < W.u 1) (h : j ≤ W.u 1-(s-W.t) ∨ C W j = 0) : A.F i j = C W j := by
  rw [A.old i hi j hj]
  apply A.Voff
  rcases h with h|h
  · exact W.neg _ (by omega)
  · have hx := Cval W j
    rw [h,Int.cast_zero,below_gap W hj] at hx
    have hh := mul_nonneg W.ha.le (W.bn (j-W.t))
    exact (mul_eq_zero.mp (show W.a*W.b (j-W.t)=0 by linarith [W.bn j])).resolve_left W.ha.ne'

include A in
theorem full (i : ℕ) (hi : i < B.d) : C W (i*W.t) = 1 ∧ C W (i*W.t+W.u 1) = 1 := by
  have h : W.b (i*W.t) ≠ 0 := by
    intro hz
    have hh := A.f0 (i+1) hi
    rw [F,zero_add,A.zero hz i hi] at hh
    contradiction
  have hp := lt_of_le_of_ne (W.bn _) (Ne.symm h)
  exact ⟨by simpa [W.u0] using full_unit hp (Nat.zero_le W.p),full_unit hp (pos1 W)⟩

def profile (s : ℤ) (hs : W.u 1 < s) (ht : W.t < s) (he : s+W.t = W.u W.p)
    (hap : ∀ i ≤ W.p, W.u i = i*W.u 1) : Profile where
  t := W.t
  s := s
  r := W.u 1
  p := W.p
  ht := W.ht
  hr := hr W
  hs := hs
  hts := ht
  endpt := (hap _ le_rfl).symm.trans he.symm
  d := B.d
  e := B.e
  F := A.F
  C := C W
  J := A.J s
  cbin := fun n => by unfold C;split <;> omega
  jbin := A.binary s he
  e0 := B.e0
  neg := A.fneg
  f0 := A.f0
  fr := A.fr
  low := A.low s hs
  vanish := vanish W
  full := A.full
  recurs := by
    intro i hi n
    rw [←A.recurs i hi n]
    exact sum_congr rfl fun j hj => by rw [hap j (Nat.le_of_lt_succ (mem_range.mp hj))]
  forward := A.forward
  reverse := fun _ => rfl

end Letac.AP.Array
