module
public import Letac.AP.Tri

/-! The first two columns after the initial discrepancy. -/
@[expose] public section
noncomputable section
namespace Letac.AP.Tri
open Finset
variable (P : Tri)

theorem limit (a : ℕ) (ha : a ≤ P.d) (hap : 0 < a) (z : ℤ) (hz : z = 0 ∨ z = P.s) :
    P.D (a*P.t+z) = ∑ i ∈ range a, P.entry i (a*P.t+z) := by
  have h (i : ℕ) (hi : a ≤ i) (hl : i ≤ P.d) :
      P.F i (a*P.t+z-(↑i+1)*P.s) = 0 ∧ P.F i (a*P.t+z-(↑i+1)*P.t) = 0 ∧
      (i < P.d → P.entry i (a*P.t+z) = 0) := by
    have ht := P.ht
    have hs := P.hts
    have hm := P.hm
    have hs' : (a:ℤ)*P.t + z < (↑i+1)*P.s := by
      have hh : (a:ℤ)*P.t ≤ i*P.s := mul_le_mul (by omega) hs.le ht.le (by omega)
      have hz' : z ≤ P.s := by omega
      have hl' : (a:ℤ)*P.t < a*P.s := mul_lt_mul_of_pos_left hs (by omega)
      have hu := mul_le_mul_of_nonneg_right (show (a:ℤ) ≤ i by omega) (show 0 ≤ P.s by omega)
      linarith
    rw [P.neg i hl _ (by omega)]
    have hx : ∀ j ≤ P.d, P.F j (a*P.t+z-(↑i+1)*P.t)=0 ∧ P.T j (a*P.t+z-(↑i+1)*P.t)=0 := by
      intro j hj
      rcases hz with rfl|rfl
      · have hn := mul_le_mul_of_nonneg_right (show (a:ℤ) ≤ i by omega) ht.le
        have hv : a*P.t+0-(↑i+1)*P.t < 0 := by linarith
        exact ⟨P.neg _ hj _ hv,P.tneg _ hj _ hv⟩
      · rw [show a*P.t+P.s-(↑i+1)*P.t = P.m-↑(i+2-a)*P.t by
          rw [Nat.cast_sub (by omega),hm];push_cast;ring]
        have hp : 0 < (↑(i+2-a):ℤ)*P.t := mul_pos (by omega) ht
        rw [P.low j hj _ (by omega),P.vanish _ (by omega),P.tvan j hj _ (by omega)]
        trivial
    refine ⟨rfl,(hx i hl).1,fun hi' => ?_⟩
    rw [entry,P.tneg _ hi' _ (by omega),(hx (i+1) hi').2,sub_self,mul_zero]
  rw [P.expand,(h P.d ha le_rfl).1,(h P.d ha le_rfl).2.1,sub_self,mul_zero,sub_zero]
  symm
  refine sum_subset (range_mono ha) fun i hi hn => ?_
  exact (h i (by rw [mem_range] at hn;omega) (mem_range.mp hi).le).2.2 (mem_range.mp hi)

structure Cut where
  k : ℕ
  hk : 2 ≤ k
  hd : k < P.d
  prev (i : ℕ) (hi : i < k-1) : P.changeAt i = 0
  ne : P.changeAt (k-1) ≠ 0

theorem have_cut : Nonempty (Cut P) := by
  classical
  have he := P.different P.ε P.trace.2
  let k := Nat.find he
  obtain ⟨hp,hd,hn⟩ := Nat.find_spec he
  change 0 < k at hp
  change k < P.d at hd
  change P.e k ≠ P.ε at hn
  have h : 2 ≤ k := by
    by_contra h
    exact hn (by rw [show k=1 by omega]; rfl)
  have hprev (j : ℕ) (hj : 0 < j) (hj' : j < k) : P.e j = P.ε := by
    by_contra hn
    exact Nat.find_min he hj' ⟨hj,by omega,hn⟩
  refine ⟨k,h,hd,?_,?_⟩
  · intro i hi
    rw [changeAt,hprev _ (by omega) (by omega)]
    by_cases hx : i = 0
    · rw [hx,P.e0,mul_one,sub_self]
    rw [hprev i (by omega) (by omega)]
    rcases P.trace.2 with he|he <;> simp [he]
  · rw [changeAt,Nat.sub_add_cancel hp,hprev (k-1) (by omega) (by omega),
      show P.ε*P.ε=P.ε by rcases P.trace.2 with h|h <;> simp [h]]
    exact sub_ne_zero.mpr hn

namespace Cut
variable {P} (Q : Cut P)
def u := Q.k*P.t
def v := Q.u + P.s-Q.k*P.s
def w := Q.u + P.t-Q.k*P.s
def f := P.changeAt (Q.k-1)
def g := P.changeAt Q.k

theorem earlier (n : ℤ) (hn : n < Q.u) : P.D n = 0 := by
  have ht := P.ht
  have hs := P.hts
  unfold u at hn
  have late (i : ℕ) (hi : Q.k-1 ≤ i) :
      n-(↑i+1)*P.s < 0 ∧ n-(↑i+1)*P.t < 0 := by
    have h := mul_le_mul_of_nonneg_right (show (Q.k:ℤ) ≤ ↑i+1 by omega) ht.le
    have h' := mul_le_mul_of_nonneg_left hs.le (show 0 ≤ (i:ℤ)+1 by omega)
    omega
  have hl := late P.d (by have := Q.hd;omega)
  rw [P.expand,P.neg _ le_rfl _ hl.1,P.neg _ le_rfl _ hl.2,sub_self,mul_zero,sub_zero]
  apply sum_eq_zero
  intro i hi
  rw [entry]
  rcases lt_or_ge i (Q.k-1) with h|h
  · rw [Q.prev _ h,zero_mul]
  have hh := mem_range.mp hi
  rw [P.tneg _ hh _ (late i h).1,P.tneg _ hh _ (late i h).2,sub_self,mul_zero]

theorem at1 (n : ℤ) : (∑ i ∈ range Q.k, P.entry i n) =
    Q.f * (P.T Q.k (n-Q.k*P.s)-P.T Q.k (n-Q.k*P.t)) := by
  have hk := Q.hk
  rw [sum_eq_single_of_mem (Q.k-1) (mem_range.mpr (by omega)),entry,
    Nat.sub_add_cancel (show 1 ≤ Q.k by omega),show (↑(Q.k-1):ℤ)+1=Q.k by omega]
  · rfl
  intro i hi hne
  rw [entry,Q.prev i (by rw [mem_range] at hi;omega),zero_mul]

theorem at2 (n : ℤ) : (∑ i ∈ range (Q.k+1), P.entry i n) =
    Q.f * (P.T Q.k (n-Q.k*P.s)-P.T Q.k (n-Q.k*P.t)) +
      Q.g * (P.T (Q.k+1) (n-(↑Q.k+1)*P.s)-P.T (Q.k+1) (n-(↑Q.k+1)*P.t)) := by
  rw [sum_range_succ,Q.at1,entry]; rfl

theorem bounds :
    Q.u < Q.k * P.s ∧ Q.v < P.t ∧ Q.w < P.t ∧ Q.w+P.s < P.m ∧ Q.w+P.s < Q.u := by
  have hs := P.hts
  have := P.hm
  have h := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ Q.k by have := Q.hk;omega)
    (sub_nonneg.mpr hs.le)
  have h2 := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ Q.k by have := Q.hk;omega) (show 0 ≤ P.s by have := P.ht;omega)
  unfold w v u
  constructor
  · exact mul_lt_mul_of_pos_left hs (by have := Q.hk;omega)
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem first_column : P.D Q.u = -Q.f ∧ P.D (Q.u + P.s) = Q.f * P.J Q.v := by
  have hd := Q.hd
  have hk := Q.hk
  have hm := P.hm
  have hs := P.hts
  have ht := P.ht
  obtain ⟨h0,hv,-,-,-⟩ := Q.bounds
  obtain ⟨hz,_,hs',_⟩ := P.tspecial Q.k hd.le
  have ha := P.limit Q.k hd.le (by omega) 0 (.inl rfl)
  rw [add_zero] at ha
  have hb := P.limit Q.k hd.le (by omega) P.s (.inr rfl)
  rw [show Q.u = Q.k*P.t from rfl, ha, hb, Q.at1, Q.at1,
    P.tneg _ hd.le _ (show Q.k*P.t-Q.k*P.s < 0 by unfold u at h0;omega), sub_self, hz,
    add_sub_cancel_left,hs',P.tlo _ hd.le _ (show Q.k*P.t+P.s-Q.k*P.s < P.m by
      unfold v u at hv;omega),←P.jshort _ (by unfold v u at hv;omega)]
  simp [v,u]

theorem second_column :
    P.D (Q.u+P.t) = Q.f * (P.J Q.w - (1-P.ε)) - Q.g ∧
    P.D (Q.u+P.m) = Q.f * (P.J (Q.w+P.s) - P.ε * P.J Q.w - (1-Q.k+P.ε)) + Q.g*P.J Q.w := by
  have hd := Q.hd
  have hk := Q.hk
  have hm := P.hm
  have hs := P.hts
  have ht := P.ht
  obtain ⟨h0,_,hw,hws,-⟩ := Q.bounds
  obtain ⟨_,ht1,_,hm1⟩ := P.tspecial Q.k hd.le
  obtain ⟨hz,_,hs',_⟩ := P.tspecial (Q.k+1) hd
  have ha := P.limit (Q.k+1) hd (by omega) 0 (.inl rfl)
  have hb := P.limit (Q.k+1) hd (by omega) P.s (.inr rfl)
  rw [add_zero,Nat.cast_succ,add_mul,one_mul] at ha
  rw [Nat.cast_succ,add_mul,one_mul,add_assoc,←hm] at hb
  rw [show Q.k*P.t = Q.u from rfl] at ha hb
  rw [ha,hb,Q.at2,Q.at2]
  have hw' : P.T Q.k Q.w = P.J Q.w := by
    rw [P.tlo _ hd.le _ (by omega),←P.jshort _ (by omega)]
  have hws' : P.T Q.k (Q.w+P.s) = P.J (Q.w+P.s)-P.ε*P.J Q.w := by
    rw [P.tlo _ hd.le _ hws,P.jlow _ hws,add_sub_cancel_right,P.jshort Q.w (by omega),
        add_sub_cancel_right]
  rw [show Q.u+P.t-Q.k*P.s=Q.w from rfl,hw',show Q.u+P.t-Q.k*P.t=P.t from
      add_sub_cancel_left Q.u P.t,ht1,P.tneg _ hd _ (show Q.u+P.t-(↑Q.k+1)*P.s<0 by linarith),
    show Q.u+P.t-(↑Q.k+1)*P.t=0 by unfold u;ring,hz,
    show Q.u+P.m-Q.k*P.s=Q.w+P.s by unfold w;omega,hws',
    show Q.u+P.m-Q.k*P.t=P.m from add_sub_cancel_left Q.u P.m,hm1,
    show Q.u+P.m-(↑Q.k+1)*P.s=Q.w by unfold w;ring_nf;omega,
    P.tlo _ hd _ (show Q.w < P.m by omega),←P.jshort _ (show Q.w<P.s by omega),
    show Q.u+P.m-(↑Q.k+1)*P.t=P.s by unfold u;ring_nf;omega,hs']
  constructor <;> ring

end Cut
end Letac.AP.Tri
