module
public import Letac.AP.Dual

/-!
The first position of disagreement of the two unit patterns would
be magnified by the dimension of the coordinate system under reversal.
This is the argument of twinheterodox, Lemma 5 of "One lighter label
in Letac's dice problem", expressed by finite coefficient recursions.
-/
@[expose] public section
noncomputable section
namespace Letac
open Finset

private theorem Raw.flip_inc (W : Raw) {i k : ℕ} (h : i < k) (h' : k ≤ W.p) :
    W.flip i < W.flip k := by
  unfold Raw.flip
  exact sub_lt_sub_left (W.inc (by omega) (by omega)) _

private theorem Raw.flip_zero (W : Raw) : W.flip 0 = 0 := by simp [Raw.flip]

namespace AP.Array
variable {W : Raw} {B : Basis W.a} (A : Array W B)

private theorem at_origin (i : ℕ) (hi : i ≤ B.d) : A.F i 0 = 1 := by
  induction i with
  | zero =>
    rw [F,V,sum_eq_single_of_mem 0 (by simp),W.u0,sub_zero,A.one W.b0 _ B.hd]
    · simp [Basis.unit]
    · intro j hj hj0
      have hh := W.inc (Nat.pos_of_ne_zero hj0) (Nat.le_of_lt_succ (mem_range.mp hj))
      rw [W.u0] at hh
      apply A.zero (W.neg _ (by omega)) _ B.hd
  | succ i ih =>
    have h := A.recurs i hi 0
    rw [sum_eq_single_of_mem 0 (by simp),W.u0,sub_zero,ih (by omega)] at h
    · exact h
    · intro j hj hj0
      have hh := W.inc (Nat.pos_of_ne_zero hj0) (Nat.le_of_lt_succ (mem_range.mp hj))
      rw [W.u0] at hh
      exact A.fneg _ hi _ (by omega)

/-- Each multiplication by the unit polynomial adds its signed
disagreement at the first discrepancy, with all earlier terms fixed. -/
private theorem multiply_disagreement {j : ℕ} {l : ℤ}
    (hj : j ≤ W.p) (h0 : 0 < j) (he : ∀ k < j, W.flip k = W.u k)
    (hl : l = min (W.u j) (W.flip j)) (hn : W.flip j ≠ W.u j)
    (i : ℕ) (hi : i ≤ B.d) (n : ℤ) (hnl : n ≤ l) :
    A.G i n - A.F i n =
      if n = l then ((B.d:ℤ)-i)*(if l = W.u j then -1 else 1) else 0 := by
  induction hi using Nat.decreasingInduction generalizing n with
  | self => simp [A.g_end]
  | of_succ i hi ih =>
    rw [←A.recursG i hi,←A.recurs i hi,←sum_sub_distrib,
      ←add_sum_erase _ _ (mem_range.mpr (show 0 < W.p+1 by omega)),
      W.flip_zero,W.u0,sub_zero,ih n hnl,
      sum_eq_single_of_mem j (mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩)]
    · have hp := W.inc h0 hj
      rw [W.u0] at hp
      have hq := W.flip_inc h0 hj
      rw [W.flip_zero] at hq
      have hh := ih (n-W.flip j) (by omega)
      rw [ite_eq_right (by omega)] at hh
      have hf : A.G (i+1) (n-W.flip j) = A.F (i+1) (n-W.flip j) := sub_eq_zero.mp hh
      rw [hf]
      rcases hnl.eq_or_lt with rfl|hle
      · rcases (show W.u j ≠ W.flip j from Ne.symm hn).lt_or_gt with ha|ha
        · rw [ite_eq_left rfl,ite_eq_left rfl,ite_eq_left (show n=W.u j by omega),A.fneg _ hi _ (by omega),
            show n-W.u j=0 by omega,A.at_origin _ hi]
          push_cast
          ring
        · rw [ite_eq_left rfl,ite_eq_left rfl,ite_eq_right (show n≠W.u j by omega),show n-W.flip j=0 by omega,
            A.at_origin _ hi,A.fneg _ hi _ (by omega)]
          push_cast
          ring
      · rw [ite_eq_right hle.ne,ite_eq_right hle.ne,A.fneg _ hi _ (by omega),A.fneg _ hi _ (by omega)]
        ring
    · intro k hk hkj
      obtain ⟨hk0,hk⟩ := mem_erase.mp hk
      have hkp := Nat.le_of_lt_succ (mem_range.mp hk)
      have hh := W.flip_inc (Nat.pos_of_ne_zero hk0) hkp
      rw [W.flip_zero] at hh
      have hh' := ih (n-W.flip k) (by omega)
      rw [ite_eq_right (by omega)] at hh'
      rcases hkj.lt_or_gt with h|h
      · rwa [←he k h]
      · have hx := W.flip_inc h hkp
        have hy := W.inc h hkp
        rw [sub_eq_zero.mp hh',A.fneg _ hi _ (by omega),A.fneg _ hi _ (by omega)]
        ring

/-- Zeros transfer to the first coordinate of the partner. -/
private theorem first_coordinate {j : ℕ} {l : ℤ}
    (hdiff : ∀ i ≤ W.p, ∀ k ≤ W.p, i ≠ k → W.b (W.u i - W.u k) = 0)
    (hj : j ≤ W.p) (he : ∀ k < j, W.flip k = W.u k)
    (hl : l = min (W.u j) (W.flip j)) : A.F 0 l = if l = W.u j then 1 else 0 := by
  rw [F,V,sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · split
    · next h => rw [h,sub_self,A.one W.b0 _ B.hd];rfl
    · next h => exact A.zero (W.neg _ (by omega)) _ B.hd
  intro k hk hkj
  have hkp := Nat.le_of_lt_succ (mem_range.mp hk)
  apply A.zero _ _ B.hd
  by_cases h : l = W.u j
  · rw [h]
    exact hdiff _ hj _ hkp hkj.symm
  rcases hkj.lt_or_gt with hkj|hkj
  · have h' : l = W.flip j := by omega
    rw [h',←he _ hkj,Raw.flip,Raw.flip,
      show W.u W.p - W.u (W.p-j) - (W.u W.p - W.u (W.p-k)) =
        W.u (W.p-k) - W.u (W.p-j) by ring]
    exact hdiff _ (by omega) _ (by omega) (by omega)
  · have h' := W.inc hkj hkp
    exact W.neg _ (by omega)

/-- Symmetry of all maximum-weight labels from binary reversal.
No symmetry of the second die is needed. -/
theorem symmetry (h : 2*W.t ≤ W.u W.p) (hd : 2 ≤ B.d)
    (hdiff : ∀ i ≤ W.p, ∀ j ≤ W.p, i ≠ j → W.b (W.u i - W.u j) = 0)
    (hbin : ∀ n, 0 ≤ A.rev n ∧ A.rev n ≤ 1) :
    ∀ i ≤ W.p, W.u (W.p-i) = W.u W.p - W.u i := by
  classical
  suffices ∀ i ≤ W.p, W.flip i = W.u i from
    fun i hi => by have := this i hi;unfold Raw.flip at this;omega
  by_contra! hx
  let j := Nat.find hx
  have hj : j ≤ W.p ∧ W.flip j ≠ W.u j := Nat.find_spec hx
  have he (k : ℕ) (hk : k < j) : W.flip k = W.u k := by
    by_contra hne
    exact Nat.find_min hx hk ⟨by omega,hne⟩
  have h0 : 0 < j := by
    by_contra! hj0
    have h0 := hj.2
    rw [show j=0 by omega,W.flip_zero,W.u0] at h0
    contradiction
  have hhalf : j ≤ W.p-j := by
    by_contra! h'
    have hh := he _ h'
    have hn := hj.2
    unfold Raw.flip at hh hn
    rw [show W.p-(W.p-j) = j by omega] at hh
    omega
  let l := min (W.u j) (W.flip j)
  have hbound : l < W.u W.p - W.t := by
    have hu : W.u j ≤ W.u (W.p-j) := by
      rcases hhalf.eq_or_lt with h'|h'
      · exact le_of_eq (congrArg W.u h')
      · exact (W.inc h' (by omega)).le
    have hn := hj.2
    unfold l
    unfold Raw.flip at hn ⊢
    omega
  have hm := A.multiply_disagreement hj.1 h0 he (l:=l) rfl hj.2
  have hv : A.rev l = A.G 0 l := by
    rw [rev,sum_eq_single_of_mem 0 (by simp),B.e0]
    · simp
    · intro k hk hk0
      have hkd := Nat.le_of_lt_succ (mem_range.mp hk)
      have hpos := W.ht
      have ht : W.u W.p-W.t ≤ (k:ℤ)*(W.u W.p-W.t) := by
        have hp : (1:ℤ) ≤ k := by omega
        simpa using mul_le_mul_of_nonneg_right hp (show 0 ≤ W.u W.p-W.t by omega)
      have hneg : l-k*(W.u W.p-W.t) < 0 := by omega
      have h' := hm k hkd (l-k*(W.u W.p-W.t)) (by omega)
      rw [ite_eq_right (by omega),A.fneg _ hkd _ hneg,sub_zero] at h'
      rw [h',mul_zero]
  have hb := hbin l
  rw [hv] at hb
  have hfirst := hm 0 (Nat.zero_le _) l le_rfl
  rw [A.first_coordinate hdiff hj.1 he (l:=l) rfl,ite_eq_left rfl] at hfirst
  split at hfirst <;> simp_all only [ite_true,ite_false,Nat.cast_zero,sub_zero,mul_neg,mul_one] <;> omega

end AP.Array
end Letac
