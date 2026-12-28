module
public import Letac.AP.Columns

/-! Sign of the discrepancy and elimination of the following coefficient. -/
@[expose] public section
noncomputable section
namespace Letac.AP.Tri.Cut
open Finset
variable {P : Tri} (Q : Cut P)

theorem col_upper (h : ℕ) (h1 : 2 ≤ h) (h2 : h ≤ P.d) :
    P.D (h*P.t+P.s) ≤ P.ε * (P.J (↑(h-1)*P.t) - P.J (h*P.t)) := by
  have hm := P.hm
  have h₁ : (h:ℤ)*P.t+P.s=(↑(h-1):ℤ)*P.t+P.m := by
    rw [Nat.cast_sub (by omega),hm];push_cast;ring
  have h₂ : (h:ℤ)*P.t+P.s-P.t=(↑(h-2):ℤ)*P.t+P.m := by
    rw [Nat.cast_sub (by omega),hm];push_cast;ring
  have h₃ : (h:ℤ)*P.t+P.s-P.m=(↑(h-1):ℤ)*P.t := by omega
  have hh := P.high (h-1) (by omega)
  rw [←h₁] at hh
  rw [D,h₂,h₃,add_sub_cancel_right,hh,P.high _ (by omega),P.full _ (by omega)]
  have := P.jbin (h*P.t+P.s)
  rcases P.trace.2 with he|he <;> rw [he] <;> linarith

theorem step (n : ℤ) (hn : n < Q.u) (he : P.ε=1) :
    P.J (n-P.s) ≤ P.J n + P.J (n-P.m) := by
  have h := Q.earlier n hn
  rw [D,he] at h
  linarith [P.rise n]

theorem zeros (he : P.ε = 1) (h : ℕ) (hl : 1 ≤ h) (hh : h < Q.k) (l : ℕ) :
    P.J (h*P.t-l*P.s) = 0 := by
  have ht := P.ht
  have hs := P.hts
  have hm := P.hm
  have hd := Q.hd
  induction h,hl using Nat.le_induction generalizing l with
  | base =>
    induction l with
    | zero => simpa [he] using P.trace.1
    | succ l ih =>
      have h1 : (1:ℕ)*P.t-l*P.s < Q.u := by
        unfold u
        have ha := mul_lt_mul_of_pos_right (show ((1:ℕ):ℤ)<Q.k by omega) ht
        have hb := mul_nonneg (show 0 ≤ (l:ℤ) by omega) (show 0 ≤ P.s by omega)
        omega
      have h2 := Q.step _ h1 he
      rw [ih,P.jneg (↑(1:ℕ)*P.t-l*P.s-P.m) (by
        have := mul_nonneg (show 0 ≤ (l:ℤ) by omega) (show 0 ≤ P.s by omega)
        simp only [Nat.cast_one,one_mul];omega)] at h2
      rw [Nat.cast_succ l,add_mul,one_mul,←sub_sub]
      exact le_antisymm (by omega) (P.jbin _).1
  | succ h hl ih =>
    induction l with
    | zero =>
      have hlim := P.limit (h+1) (by omega) (by omega) P.s (.inr rfl)
      rw [sum_eq_zero (fun i hi => by
        rw [entry,Q.prev i (by rw [mem_range] at hi;omega),zero_mul])] at hlim
      have hprev := ih (by omega) 0
      have hcol := col_upper (P:=P) (h+1) (by omega) (by omega)
      rw [hlim,he,one_mul,Nat.add_sub_cancel] at hcol
      rw [Nat.cast_zero,zero_mul,sub_zero] at hprev ⊢
      exact le_antisymm (by omega) (P.jbin _).1
    | succ l ihl =>
      have h1 : ↑(h+1)*P.t-l*P.s < Q.u := by
        unfold u
        have ha := mul_lt_mul_of_pos_right (show (↑(h+1):ℤ)<Q.k by omega) ht
        have hb := mul_nonneg (show 0 ≤ (l:ℤ) by omega) (show 0 ≤ P.s by omega)
        omega
      have h2 := Q.step _ h1 he
      rw [ihl,show ↑(h+1)*P.t-l*P.s-P.m=h*P.t-↑(l+1)*P.s by rw [hm];push_cast;ring,
          ih (by omega) (l+1)] at h2
      rw [Nat.cast_succ l,add_mul,one_mul,←sub_sub]
      exact le_antisymm (by omega) (P.jbin _).1

theorem descent (he : P.ε = 1) (l : ℕ) :
    P.J (Q.u-↑(l+1)*P.s) ≤ P.J (Q.u-P.s) := by
  have ht := P.ht
  have hs := P.hts
  have hm := P.hm
  have hk := Q.hk
  induction l with
  | zero => simp
  | succ l ih =>
    have hp : 0 < (↑(l+1):ℤ)*P.s := mul_pos (by omega) (by omega)
    have ha := Q.step (Q.u-↑(l+1)*P.s) (by omega) he
    rw [show Q.u-↑(l+1)*P.s-P.m=↑(Q.k-1)*P.t-↑(l+2)*P.s by
      rw [hm,u,Nat.cast_sub (by omega)];push_cast;ring,
      Q.zeros he (Q.k-1) (by omega) (by omega) (l+2)] at ha
    rw [Nat.cast_succ (l+1),add_mul,one_mul,←sub_sub]
    omega

theorem sign : P.J Q.u = 0 ∧ 1 ≤ Q.f ∧ 1+P.ε < Q.k := by
  have hk := Q.hk
  have hd := Q.hd
  have hm := P.hm
  have hs := P.hts
  have ht := P.ht
  have hf : Q.f ≠ 0 := Q.ne
  have hc : P.C Q.u = 1 := P.full Q.k hd.le
  have hc' : P.C (Q.u-P.t) = 1 := by
    rw [show Q.u-P.t=↑(Q.k-1)*P.t by rw [u,Nat.cast_sub (by omega)];push_cast;ring]
    exact P.full _ (by omega)
  have hj := P.jbin Q.u
  obtain ⟨ha,hb⟩ := Q.first_column
  rw [D,hc,hc'] at ha
  rcases P.trace.2 with he|he
  · rw [he,zero_mul] at ha
    omega
  have jz := Q.zeros he (Q.k-1) (by omega) (by omega) 1
  rw [show ↑(Q.k-1)*P.t-↑(1:ℕ)*P.s=Q.u-P.m by rw [u,Nat.cast_sub (by omega),hm];push_cast;ring] at jz
  have jprev := Q.zeros he (Q.k-1) (by omega) (by omega) 0
  rw [Nat.cast_zero,zero_mul,sub_zero] at jprev
  have hcol := col_upper (P:=P) Q.k hk hd.le
  rw [jprev,he,one_mul,show Q.k*P.t=Q.u from rfl,hb] at hcol
  rw [he,one_mul,jz] at ha
  have hdesc := Q.descent he (Q.k-2)
  rw [show Q.u-↑(Q.k-2+1)*P.s=Q.v by
    rw [v,Nat.cast_add,Nat.cast_sub (by omega)];push_cast;ring] at hdesc
  have hv := P.jbin Q.v
  have hc0 := P.cbin (Q.u-P.m)
  have jv : P.J Q.v = 0 := by
    by_contra h
    rw [show P.J Q.v=1 by omega,mul_one] at hcol
    omega
  rw [jv,mul_zero] at hcol
  have hc2 : Q.k ≠ 2 := by
    intro heq
    rw [show Q.v=Q.u-P.s by rw [v,heq];norm_num;ring] at jv
    rw [P.cneg _ (by rw [u,heq]; norm_num;omega)] at ha
    omega
  omega

include Q in
theorem eliminate : False := by
  have hs := P.hts
  have ht := P.ht
  have hm := P.hm
  have hk := Q.hk
  have hd := Q.hd
  obtain ⟨h₁,h₂⟩ := Q.second_column
  obtain ⟨hj,hf,hk'⟩ := Q.sign
  have hw : P.J Q.w=0 ∨ P.J Q.w=1 := by have := P.jbin Q.w;omega
  have h₃ : P.D (Q.u+P.m)+P.J Q.w*P.D (Q.u+P.t) =
      Q.f * (↑Q.k-1-P.ε+P.J (Q.w+P.s)) := by
    rw [h₁,h₂]
    rcases hw with h|h <;> rw [h] <;> ring
  have h₄ : P.J (Q.w+P.s) < P.D (Q.u+P.m)+P.J Q.w*P.D (Q.u+P.t) := by
    rw [h₃]
    have := (P.jbin (Q.w+P.s)).1
    have := mul_le_mul_of_nonneg_right hf (show 0 ≤ ↑Q.k-1-P.ε+P.J (Q.w+P.s) by omega)
    omega
  have hcol := col_upper (P:=P) (Q.k+1) (by omega) hd
  rw [Nat.add_sub_cancel,Nat.cast_succ,add_mul,one_mul,add_assoc,←hm,
    show Q.k*P.t=Q.u from rfl,hj] at hcol
  have ht' : P.C (Q.u+P.t)=1 := by
    have := P.full (Q.k+1) hd
    rw [Nat.cast_succ,add_mul,one_mul] at this
    exact this
  have hsum : P.D (Q.u+P.m)+P.J Q.w*P.D (Q.u+P.t) ≤ P.ε*P.J Q.w := by
    rw [show P.D (Q.u+P.t) = P.J (Q.u+P.t)-P.C (Q.u+P.t) + P.ε * (P.J (Q.u+P.t-P.m)-P.J (Q.u+P.t-P.s)-P.C (Q.u+P.t-P.m)+P.C (Q.u+P.t-P.t)) from rfl,ht',add_sub_cancel_right,
      show Q.u+P.t-P.m=Q.u-P.s by omega,show P.C Q.u=1 from P.full _ hd.le]
    have := P.jbin (Q.u+P.t)
    have := P.jbin (Q.u-P.s)
    have := P.jbin (Q.u+P.t-P.s)
    have := P.cbin (Q.u-P.s)
    rcases hw with h|h <;> rcases P.trace.2 with he|he <;> rw [h,he] <;> rw [he] at hcol <;> linarith
  have hstrict := lt_of_lt_of_le h₄ hsum
  rcases P.trace.2 with he|he
  · rw [he,zero_mul] at hstrict
    exact (P.jbin _).1.not_gt hstrict
  rw [he,one_mul] at hstrict
  have hstep := Q.step (Q.w+P.s) Q.bounds.2.2.2.2 he
  rw [add_sub_cancel_right,P.jneg _ (sub_neg.mpr Q.bounds.2.2.2.1)] at hstep
  omega

end Letac.AP.Tri.Cut
