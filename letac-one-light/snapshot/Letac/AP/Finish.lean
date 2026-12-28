module
public import Letac.AP.Make
public import Letac.Symmetric
public import Letac.Orient

@[expose] public section
noncomputable section
namespace Letac.AP
open Finset Basis
variable {W : Raw} {B : Basis W.a}

theorem tzero {k : ℕ} (hp : 0 < k) (hk : k ≤ W.p) : W.b (W.t-W.u k) = 0 := by
  have hw := W.inc hp hk
  rw [W.u0] at hw
  apply (early W (by omega : W.t-W.u k < W.t)).resolve_right
  intro h
  have hb := mass_mono W.t hk
  rw [h,sub_self,W.b0,mul_one] at hb
  rcases mbin W W.t with h|h <;> linarith [W.ha]

theorem trow (hap : ∀ i ≤ W.p, W.u i = i*W.u 1) {i : ℕ} (hp : 0 < i) (hi : i ≤ W.p) :
    W.b (W.t+W.u i) = if i=1 then W.a else 0 := by
  have row (k : ℕ) (hk : k ≤ W.p) :
      (∑ j ∈ range (W.p+1), W.b (W.t+W.u k-W.u j)) + W.a*W.b (W.u k) = 1 := by
    have h := Cval W (W.t+W.u k)
    rw [full_unit (tpos W) hk,Int.cast_one,mass,add_sub_cancel_left] at h
    exact h.symm
  cases i with
  | zero => omega
  | succ i =>
    have h := row (i+1) hi
    have h' := row i (by omega)
    have hh : (∑ j ∈ range W.p, W.b (W.t+W.u (i+1)-W.u (j+1))) =
        ∑ j ∈ range W.p, W.b (W.t+W.u i-W.u j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [hap (i+1) hi,hap i (by omega),hap (j+1) hj,hap j hj.le]
      push_cast
      congr 1
      ring
    have endz := tzero (W:=W) (k:=W.p-i) (by omega) (by omega)
    rw [W.symm i (by omega),show W.t-(W.u W.p-W.u i)=W.t+W.u i-W.u W.p by omega] at endz
    rw [sum_range_succ',hh,W.u0,sub_zero,(origin W hi hp).1] at h
    rw [sum_range_succ,endz] at h'
    rcases Nat.eq_zero_or_pos i with he|he
    · subst i
      rw [W.u0,W.b0] at h'
      rw [W.u0] at h
      rw [ite_eq_left rfl];linarith
    · rw [(origin W (by omega : i ≤ W.p) he).1] at h'
      rw [ite_eq_right (by omega)];linarith

namespace Array
variable (A : Array W B)

theorem oneval {j : ℤ} (hj : j < W.t) : (A.F 1 j:ℝ) = W.b j := by
  rcases early W hj with h|h
  · simp [F,A.zero h _ B.hd,h]
  · simp [F,A.one h _ B.hd,h,unit]

theorem coeff_a (h1 : B.e 1 = 1) (h2 : B.e 2 = 1) {j : ℤ}
    (h : W.b j = W.a) : B.coeff (A.Y j) = 0 := by
  have he : B.value (A.Y j) = B.value (fun i => unit 0 i-unit 1 i) := by
    rw [A.repr,h,B.sub,B.single B.hd,B.single (deg B),B.step 0 B.hd,B.q0]
    norm_num [h1]
  unfold Basis.coeff
  have hh := B.unique he
  rw [← sum_subset (s₁:=({0,1}:Finset ℕ)) (by
    have := deg B; simp [insert_subset_iff];omega)]
  · rw [sum_pair (by decide),hh _ B.hd,hh _ (deg B)]
    simp [unit,h1,h2]
  · intro i hi hn
    simp at hn
    rw [hh i (mem_range.mp hi)]
    simp [unit,hn.1,hn.2]

theorem row_two (hap : ∀ i ≤ W.p, W.u i = i*W.u 1) (h1 : B.e 1 = 1) (h2 : B.e 2 = 1)
    (i : ℕ) (hp : 0 < i) (hi : i ≤ W.p) : A.F 0 (2*W.t+i*W.u 1) = 1 := by
  have ht : 0 < W.b (2*W.t) := by
    have hd : 2 < B.d := by
      obtain ⟨k,hk,hd,he⟩ := different B 1 (.inr rfl)
      have : k ≠ 1 := by rintro rfl;contradiction
      omega
    apply lt_of_le_of_ne (W.bn _)
    intro h
    have hz := A.zero h.symm 2 hd
    have hf := A.f0 3 hd
    norm_num [F] at hf hz
    exact one_ne_zero (hf.symm.trans hz)
  rw [←hap _ hi,F,A.V0,full_unit ht hi,show 2*W.t+W.u i-W.t=W.t+W.u i by omega]
  have hy := trow hap hp hi
  split at hy
  · rw [A.coeff_a h1 h2 hy,sub_zero]
  · have hz : B.coeff (A.Y (W.t+W.u i)) = 0 :=
      sum_eq_zero fun j hj => by rw [A.zero hy j (mem_range.mp hj),mul_zero]
    rw [hz,sub_zero]


theorem mid (h1 : B.e 1 = 1) (j : ℤ) (hj : j < 2*W.t) :
    W.b j = A.F 1 j + (1-W.a)*A.F 2 (j-W.t) := by
  have h := A.repr j
  unfold value at h
  have hs : ({0,1} : Finset ℕ) ⊆ range B.d := by
    have := deg B;simp [insert_subset_iff];omega
  rw [←sum_subset hs,sum_pair (by decide),B.q0,B.step 0 B.hd] at h
  · norm_num [B.q0,h1] at h
    simp [F]
    linarith
  · intro i hi hn
    simp at hn
    have ht := W.ht
    have hl := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ i by omega) ht.le
    have hz := A.fneg (i+1) (mem_range.mp hi) (j-i*W.t) (by omega)
    rw [F,sub_add_cancel] at hz
    rw [hz,Int.cast_zero,zero_mul]

theorem contradiction (s : ℤ) (hs : W.u 1 < s) (ht : W.t < s) (he : s+W.t = W.u W.p)
    (hap : ∀ i ≤ W.p, W.u i = i*W.u 1) (A : Array W B) : False := by
  let D := A.profile s hs ht he hap
  have hb (j : ℤ) (hj : j < W.t) : 0 ≤ A.F 1 j ∧ A.F 1 j ≤ 1 := by
    have hx := A.oneval hj
    exact ⟨by exact_mod_cast ((W.bn j).trans_eq hx.symm),by exact_mod_cast hx.le.trans (W.bound j)⟩
  refine D.impossible ⟨different B 0 (.inl rfl),different B 1 (.inr rfl),
    ?_,?_,A.row_two hap,hb,?_,?_,?_⟩
  · intro h1
    have hx := A.mid h1 W.t (by have := W.ht;omega)
    rw [sub_self,A.f0 2 (deg B),(first W).1] at hx
    change A.F 1 W.t = 0
    exact_mod_cast (show (A.F 1 W.t:ℝ)=0 by push_cast at hx;linarith)
  · intro i hp hi
    change A.F 0 (W.t+i*W.u 1) = 1
    rw [← hap _ hi,A.Voff _ (by rw [add_sub_cancel_left];exact (origin W hi hp).1),
      full_unit (tpos W) hi]
  · intro j hj hz
    have hr' := hr W
    change j < W.t at hj
    change A.F 1 j = 1 at hz
    have ho : W.b j = 1 := by rw [←A.oneval hj,hz,Int.cast_one]
    have hu := meter j (Nat.zero_le W.p) (pos1 W) (by decide)
    rw [W.u0,sub_zero,ho] at hu
    have hv := mul_nonneg W.ha.le (W.bn (j-W.t))
    have hh : W.b (j-W.u 1) = 0 := by linarith [W.bn (j-W.u 1)]
    rw [←A.oneval (by omega)] at hh
    change A.F 1 (j-W.u 1) = 0
    exact_mod_cast hh
  · intro h1 j hj
    change j < 2*W.t at hj
    have hx := A.mid h1 j hj
    have hh : A.F 2 (j-W.t) = A.F 1 (j-W.t) - A.F 1 (j-W.t-W.u 1) :=
      D.low2 (deg B) _ (show j-W.t ≤ W.t by omega)
    have hr' := hr W
    have hu := hb (j-W.t) (by omega)
    have hv := hb (j-W.t-W.u 1) (by omega)
    have hl : (A.F 2 (j-W.t):ℝ) ≤ 1 := by exact_mod_cast (show A.F 2 (j-W.t) ≤ 1 by omega)
    change 0 ≤ A.F 1 j
    by_contra hn
    have hneg : (A.F 1 j:ℝ) ≤ -1 := by exact_mod_cast (show A.F 1 j ≤ -1 by omega)
    have hm := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr W.small.le)
    linarith [W.bn j,W.ha]
  · have hz := (first W).2
    rw [←A.oneval (by have := hr W;omega)] at hz
    change A.F 1 (W.t-W.u 1) = 0
    exact_mod_cast hz

end Array

theorem no_left (W : Raw) (hp : 2 ≤ W.p) (hap : ∀ i ≤ W.p, W.u i = i*W.u 1) (h : 2*W.t ≤ W.u W.p) :
    False := by
  have ht : 2*W.t < W.u W.p := by
    have hz := (origin W le_rfl (by have := W.hp;omega)).2
    have hh := tpos W
    by_contra hn
    rw [show W.u W.p-W.t=W.t by omega] at hz
    exact hh.ne' hz
  have hh : 2*W.u 1 ≤ W.u W.p := by
    have hw := hp
    have := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ W.p by omega) (hr W).le
    exact this.trans_eq (hap _ le_rfl).symm
  obtain ⟨B⟩ := basis W
  choose Y hy using coordinates W B
  exact Array.contradiction (B:=B) (W.u W.p-W.t) (by omega) (by omega)
    (by omega) hap ⟨Y,hy⟩

end Letac.AP

namespace Letac

theorem Weak.no_ap (W : Weak) (hap : ∀ i ≤ W.p, W.u i = i*W.u 1) : False := by
  rcases le_or_gt (2*W.t) (W.u W.p) with h|h
  · exact AP.no_left W.toRaw W.hp hap h
  obtain ⟨E,h₁,h₂,h₃,-⟩ := W.reverse_exists
  apply AP.no_left E.toRaw E.hp
  all_goals simp only [Weak.toRaw]
  · rwa [h₁,h₂]
  · rw [h₁,h₂,h₃];omega

end Letac
