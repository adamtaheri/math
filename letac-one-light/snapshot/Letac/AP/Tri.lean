module
public import Letac.One

/-!
Two unit labels. We adapt Baravelli's two-column calculation
(Hexagon 2611.00674v3, Lemma 2) to the integral coordinates F.
Working directly with first differences of the e_i avoids power series.
-/
@[expose] public section
noncomputable section
namespace Letac.AP
open Finset

structure Tri where
  t : ℤ
  s : ℤ
  m : ℤ
  ht : 0 < t
  hts : t < s
  hm : m = t+s
  d : ℕ
  hd : 2 ≤ d
  e : ℕ → ℤ
  F : ℕ → ℤ → ℤ
  C : ℤ → ℤ
  J : ℤ → ℤ
  cbin (n : ℤ) : 0 ≤ C n ∧ C n ≤ 1
  jbin (n : ℤ) : 0 ≤ J n ∧ J n ≤ 1
  cneg (n : ℤ) : n < 0 → C n = 0
  jneg (n : ℤ) : n < 0 → J n = 0
  rise (n : ℤ) : C (n-t) ≤ C n + C (n-m)
  e0 : e 0 = 1
  different (c : ℤ) (hc : c = 0 ∨ c = 1) : ∃ i, 0 < i ∧ i < d ∧ e i ≠ c
  neg (i : ℕ) (hi : i ≤ d) (j : ℤ) : j < 0 → F i j = 0
  f0 (i : ℕ) (hi : i ≤ d) : F i 0 = 1
  fm (i : ℕ) (hi : i ≤ d) : F i m = 1-i
  low (i : ℕ) (hi : i ≤ d) (j : ℤ) (hj : j < m) : F i j = F 0 j
  vanish (i : ℕ) (hi : 0 < i) : F 0 (m-i*t) = 0
  full (i : ℕ) (hi : i ≤ d) : C (i*t) = 1
  high (i : ℕ) (hi : i < d) : C (i*t+m) = 1
  recurs (i : ℕ) (hi : i < d) (n : ℤ) : F (i+1) n + F (i+1) (n-m) = F i n
  forward (n : ℤ) : C n = ∑ i ∈ range (d+1), e i * F i (n-i*t)
  reverse (n : ℤ) : J n = ∑ i ∈ range (d+1), e i * F i (n-i*s)

namespace Tri
variable (P : Tri)
def ε := P.e 1
def changeAt (i : ℕ) := P.e (i+1) - P.ε * P.e i
def D (n : ℤ) :=
  P.J n - P.C n + P.ε * (P.J (n-P.m) - P.J (n-P.s) - P.C (n-P.m) + P.C (n-P.t))

private theorem early (w : ℤ) (hw : 0 < w) (G : ℤ → ℤ)
    (eq : ∀ n, G n = ∑ i ∈ range (P.d+1), P.e i * P.F i (n-i*w))
    (n : ℤ) (h : n < 2*w) : G n = P.F 0 n + P.ε * P.F 1 (n-w) := by
  have := P.hd
  rw [eq,←sum_subset (range_mono (by omega : 2 ≤ P.d+1))]
  · norm_num [sum_range_succ,P.e0,ε]
  intro i hi hn
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mem_range] at hn
  have hm := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ i by omega) hw.le
  rw [P.neg i hi' _ (by omega),mul_zero]

theorem jlow (n : ℤ) (hn : n < P.m) :
    P.J n = P.F 0 n + P.ε * P.F 0 (n-P.s) := by
  have := P.ht
  have := P.hts
  have := P.hm
  have := P.hd
  rw [P.early P.s (by omega) P.J P.reverse n (by omega), P.low 1 (by omega) _ (by omega)]

theorem jshort (n : ℤ) (hn : n < P.s) : P.J n = P.F 0 n := by
  have := P.ht
  have := P.hm
  rw [P.jlow _ (by omega),P.neg 0 (by omega) (n-P.s) (by omega),mul_zero,add_zero]

theorem trace : P.J P.t = 1-P.ε ∧ (P.ε = 0 ∨ P.ε = 1) := by
  have := P.hd
  have ht := P.ht
  have h := P.early P.t ht P.C P.forward P.t (by omega)
  have h1 := P.full 1 (by omega)
  rw [Nat.cast_one,one_mul] at h1
  rw [h1,sub_self,P.f0 _ (by omega),mul_one,←P.jshort _ P.hts] at h
  have := P.jbin P.t
  omega

def T (i : ℕ) (n : ℤ) := P.F i n + P.ε * P.F i (n-P.m)

theorem tneg (i : ℕ) (hi : i ≤ P.d) (n : ℤ) (hn : n < 0) : P.T i n = 0 := by
  have := P.ht
  have := P.hts
  have := P.hm
  rw [T,P.neg _ hi _ hn,P.neg _ hi _ (by omega)];ring

theorem tlo (i : ℕ) (hi : i ≤ P.d) (n : ℤ) (hn : n < P.m) :
    P.T i n = P.F 0 n := by
  rw [T,P.low _ hi _ hn,P.neg _ hi _ (by omega),mul_zero,add_zero]

theorem tvan (i : ℕ) (hi : i ≤ P.d) (j : ℕ) (hj : 0 < j) :
    P.T i (P.m-j*P.t) = 0 := by
  have hp : 0 < (j:ℤ)*P.t := mul_pos (by omega) P.ht
  rw [P.tlo _ hi _ (by omega),P.vanish _ hj]

theorem tspecial (i : ℕ) (hi : i ≤ P.d) :
    P.T i 0 = 1 ∧ P.T i P.t = 1-P.ε ∧ P.T i P.s = 0 ∧ P.T i P.m = 1-i+P.ε := by
  have := P.ht
  have := P.hts
  have := P.hm
  have hh := P.tvan i hi 1 (by decide)
  rw [Nat.cast_one,one_mul,show P.m-P.t=P.s by omega] at hh
  rw [P.tlo i hi 0 (by omega),P.f0 0 (by omega),P.tlo i hi P.t (by omega),
       ←P.jshort _ P.hts,P.trace.1,hh,T,P.fm _ hi,sub_self,P.f0 _ hi,mul_one]
  simp

theorem link (i : ℕ) (hi : i < P.d) (n : ℤ) :
    P.ε * P.T (i+1) n = P.ε * P.F i n := by
  rcases P.trace.2 with h|h
  · rw [h,zero_mul,zero_mul]
  · rw [T,h,one_mul,one_mul,one_mul,P.recurs _ hi]

private theorem expandOne (w : ℤ) (G : ℤ → ℤ)
    (eq : ∀ n, G n = ∑ i ∈ range (P.d+1), P.e i * P.F i (n-i*w)) (n : ℤ) :
    G n + P.ε * (G (n-P.m)-G (n-w)) =
      P.T 0 n + (∑ i ∈ range P.d, P.changeAt i * P.T (i+1) (n-(↑i+1)*w)) -
        P.ε * P.e P.d * P.F P.d (n-(↑P.d+1)*w) := by
  have h : G n + P.ε * G (n-P.m) =
      ∑ i ∈ range (P.d+1), P.e i * P.T i (n-i*w) := by
    rw [eq,eq,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [T,sub_right_comm]; ring
  rw [mul_sub,←add_sub_assoc,h,sum_range_succ',eq (n-w),sum_range_succ,
    P.e0,Nat.cast_zero,zero_mul,sub_zero,one_mul]
  have hp (i : ℕ) : n-w-↑i*w = n-((i:ℤ)+1)*w := by ring
  simp only [Nat.cast_succ,hp,mul_add,mul_sum,←mul_assoc]
  rw [←sub_sub,add_comm _ (P.T 0 n),add_sub_assoc,←sum_sub_distrib]
  congr 2
  refine sum_congr rfl fun i hi => ?_
  rw [changeAt,sub_mul,mul_right_comm P.ε (P.e i) (P.T (i+1) _), P.link _ (mem_range.mp hi)]
  ring

def entry (i : ℕ) (n : ℤ) := P.changeAt i *
  (P.T (i+1) (n-(↑i+1)*P.s) - P.T (i+1) (n-(↑i+1)*P.t))

theorem expand (n : ℤ) :
    P.D n = (∑ i ∈ range P.d, P.entry i n) -
      P.ε * P.e P.d * (P.F P.d (n-(↑P.d+1)*P.s)-P.F P.d (n-(↑P.d+1)*P.t)) := by
  rw [show P.D n = (P.J n + P.ε * (P.J (n-P.m)-P.J (n-P.s))) -
      (P.C n + P.ε * (P.C (n-P.m)-P.C (n-P.t))) by unfold D;ring,
    P.expandOne P.s P.J P.reverse,P.expandOne P.t P.C P.forward]
  simp only [entry,mul_sub,sum_sub_distrib]
  ring
end Tri
end Letac.AP
