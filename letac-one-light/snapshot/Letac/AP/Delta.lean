module
public import Letac.One

/-!
For an arithmetic progression the first discrepancy can be at most two.
The comparison below does not need a separate estimate from the far end.
-/

@[expose] public section
noncomputable section
namespace Letac.AP
open Finset

structure Profile where
  t : ℤ
  s : ℤ
  r : ℤ
  p : ℕ
  ht : 0 < t
  hr : 0 < r
  hs : r < s
  hts : t < s
  endpt : p*r = s+t
  d : ℕ
  e : ℕ → ℤ
  F : ℕ → ℤ → ℤ
  C : ℤ → ℤ
  J : ℤ → ℤ
  cbin (n : ℤ) : 0 ≤ C n ∧ C n ≤ 1
  jbin (n : ℤ) : 0 ≤ J n ∧ J n ≤ 1
  e0 : e 0 = 1
  neg (i : ℕ) (hi : i ≤ d) (j : ℤ) : j < 0 → F i j = 0
  f0 (i : ℕ) (hi : i ≤ d) : F i 0 = 1
  fr (i : ℕ) (hi : i ≤ d) : F i r = 1-i
  low (i : ℕ) (hi : i ≤ d) (j : ℤ) : j < r → (j ≤ r-(s-t) ∨ C j = 0) → F i j = C j
  vanish (i : ℕ) (hi : 0 < i) : C (r-i*t) = 0
  full (i : ℕ) (hi : i < d) : C (i*t) = 1 ∧ C (i*t+r) = 1
  recurs (i : ℕ) (hi : i < d) (n : ℤ) :
    ∑ h ∈ range (p+1), F (i+1) (n-h*r) = F i n
  forward (n : ℤ) : C n = ∑ i ∈ range (d+1), e i * F i (n-i*t)
  reverse (n : ℤ) : J n = ∑ i ∈ range (d+1), e i * F i (n-i*s)

namespace Profile
variable (D : Profile)
def E (n : ℤ) := (∑ i ∈ range (D.p+1), (D.J (n-i*D.r) - D.C (n-i*D.r))) -
    D.J (n-D.s) + D.C (n-D.t)
def U (f : ℤ → ℤ) (n : ℤ) := ∑ i ∈ range (D.p+1), f (n-i*D.r)

theorem shift (f : ℤ → ℤ) (n : ℤ) :
    D.U f (n+D.r) - D.U f n = f (n+D.r) - f (n-(D.s+D.t)) := by
  unfold U
  rw [sum_range_succ',sum_range_succ (fun i : ℕ => f (n-i*D.r)), D.endpt]
  have h : (∑ i ∈ range D.p, f (n+D.r-(↑(i+1))*D.r)) =
      ∑ i ∈ range D.p, f (n-i*D.r) := by
    refine sum_congr rfl fun i _ => ?_
    push_cast
    rw [add_mul,one_mul]
    congr 1
    omega
  rw [h]
  simp

private theorem unfold_sum (g : ℤ → ℤ) (w n : ℤ)
    (hg : ∀ j, g j = ∑ i ∈ range (D.d+1), D.e i * D.F i (j-i*w)) :
    D.U g n - g (n-w) =
      D.U (D.F 0) n + (∑ i ∈ range D.d,
        (D.e (i+1)-D.e i) * D.F i (n-(↑i+1)*w)) -
      D.e D.d * D.F D.d (n-(↑D.d+1)*w) := by
  have hu : D.U g n = ∑ i ∈ range (D.d+1), D.e i * D.U (D.F i) (n-i*w) := by
    unfold U
    simp_rw [hg, Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun h _ => ?_
    rw [sub_right_comm]
  rw [hu, sum_range_succ', hg, sum_range_succ (fun i : ℕ => D.e i * D.F i (n-w-i*w))]
  simp only [D.e0, Nat.cast_zero,zero_mul,sub_zero,one_mul,Int.natCast_add,Nat.cast_one]
  have hr (i : ℕ) (hi : i ∈ range D.d) : D.U (D.F (i+1)) (n-(↑i+1)*w) =
      D.F i (n-(↑i+1)*w) := D.recurs i (mem_range.mp hi) _
  rw [sum_congr rfl (fun i hi => congrArg (D.e (i+1) * ·) (hr i hi))]
  simp only [sub_mul, sum_sub_distrib,add_mul,one_mul,←sub_sub]
  simp only [sub_right_comm _ w]
  ring

theorem expand (n : ℤ) :
    D.E n = (∑ i ∈ range D.d,
      (D.e (i+1)-D.e i) * (D.F i (n-(↑i+1)*D.s) - D.F i (n-(↑i+1)*D.t))) -
    D.e D.d * (D.F D.d (n-(↑D.d+1)*D.s) - D.F D.d (n-(↑D.d+1)*D.t)) := by
  rw [show D.E n = (D.U D.J n-D.J (n-D.s)) - (D.U D.C n-D.C (n-D.t)) by
        unfold E U; rw [sum_sub_distrib]; ring,
      D.unfold_sum D.J D.s n D.reverse, D.unfold_sum D.C D.t n D.forward]
  simp only [mul_sub, sum_sub_distrib]
  ring


private theorem initial (n : ℤ) (hn : n < D.t) : D.J n = D.C n := by
  rw [D.reverse,D.forward]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  by_cases h : i = 0
  · simp [h]
  have ha : (1 : ℤ) ≤ i := by omega
  have hs := D.hts
  have ht := D.ht
  rw [D.neg i hi' _ (by nlinarith), D.neg i hi' _ (by nlinarith)]

private theorem late {i k : ℕ} (hi : i ≤ D.d) (hk : k ≤ i) :
    D.F i (k*D.t-(↑i+1)*D.s) = 0 ∧ D.F i (k*D.t-(↑i+1)*D.t) = 0 ∧
    D.F i (k*D.t+D.r-(↑i+1)*D.s) = 0 ∧ D.F i (k*D.t+D.r-(↑i+1)*D.t) = 0 := by
  have hs := D.hs
  have ht := D.ht
  have hr := D.hr
  have hs' := D.hts
  have hki : (k : ℤ) ≤ i := by omega
  have hl : (k : ℤ)*D.t ≤ i*D.s := mul_le_mul hki hs'.le ht.le (by omega)
  have hl' := mul_le_mul_of_nonneg_right hki ht.le
  refine ⟨D.neg i hi _ (by linarith),D.neg i hi _ (by linarith),
    D.neg i hi _ (by linarith),?_⟩
  have h0 : D.C (k*D.t+D.r-(↑i+1)*D.t) = 0 := by
    convert D.vanish (i+1-k) (by omega) using 2
    rw [Nat.cast_sub (by omega : k ≤ i+1),Nat.cast_add,Nat.cast_one]
    ring
  rw [D.low i hi _ (by linarith) (.inr h0),h0]

theorem first {k : ℕ} (hk : k < D.d)
    (prev : ∀ i < k, D.e (i+1) = D.e i) :
    let n := ((k:ℤ)+1)*D.t
    let w := D.r - ((k:ℤ)+1)*(D.s-D.t)
    D.E n = D.e k - D.e (k+1) ∧
    D.E (n+D.r) = (D.e k-D.e (k+1)) * (1-k-D.C w) := by
  let n := ((k:ℤ)+1)*D.t
  let w := D.r - ((k:ℤ)+1)*(D.s-D.t)
  have hn : (↑(k+1) : ℤ) * D.t = n := by simp [n]
  have hlate (i : ℕ) (hi : i ≤ D.d) (hki : k < i) (z : ℤ) (hz : z = n ∨ z = n+D.r) :
      D.F i (z-(↑i+1)*D.s) = 0 ∧ D.F i (z-(↑i+1)*D.t) = 0 := by
    have h := D.late hi (show k+1 ≤ i by omega)
    rw [hn] at h
    rcases hz with rfl | rfl
    · exact ⟨h.1,h.2.1⟩
    · exact h.2.2
  have key (z : ℤ) (hz : z = n ∨ z = n+D.r) : D.E z =
      (D.e (k+1)-D.e k)*(D.F k (z-(↑k+1)*D.s)-D.F k (z-(↑k+1)*D.t)) := by
    rw [D.expand, (hlate D.d le_rfl hk z hz).1,(hlate D.d le_rfl hk z hz).2,
      sub_self,mul_zero,sub_zero,sum_eq_single_of_mem k (mem_range.mpr hk)]
    intro i hi hne
    rcases lt_or_gt_of_ne hne with h | h
    · rw [prev i h,sub_self,zero_mul]
    · obtain ⟨h₁,h₂⟩ := hlate i (mem_range.mp hi).le h z hz
      rw [h₁,h₂,sub_self,mul_zero]
  have hs : n < (↑k+1)*D.s := mul_lt_mul_of_pos_left D.hts (by omega)
  have hz : n+D.r-((k:ℤ)+1)*D.s ≤ D.r-(D.s-D.t) := by
    unfold n; nlinarith [D.hts]
  change D.E n = _ ∧ D.E (n+D.r) = _
  rw [key n (.inl rfl),key (n+D.r) (.inr rfl), D.neg k hk.le _ (by omega),
    show n-((k:ℤ)+1)*D.t = 0 from sub_self _,
    show n+D.r-((k:ℤ)+1)*D.t = D.r from add_sub_cancel_left _ _,
    D.f0 k hk.le, D.fr k hk.le, D.low k hk.le _ (by omega) (.inl hz),
    show n+D.r-((k:ℤ)+1)*D.s = w by unfold n w; ring]
  change _ ∧ _ = _ * (1 - ↑k - D.C w)
  constructor <;> ring


theorem bound {k : ℕ} (hk : k+1 < D.d)
    (prev : ∀ i < k, D.e (i+1) = D.e i)
    (hne : D.e (k+1) ≠ D.e k) :
    k ≤ 1 ∨ k = 2 ∧ D.e (k+1) < D.e k ∨
    k = 3 ∧ D.J (3*D.t-D.s) - D.C (3*D.t-D.s) = 1 := by
  let n := ((k:ℤ)+1)*D.t
  let w := D.r - ((k:ℤ)+1)*(D.s-D.t)
  let f := D.e k-D.e (k+1)
  have hf : f ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  obtain ⟨h₁,h₂⟩ := D.first (show k < D.d by omega) prev
  have hdiff : D.E (n+D.r)-D.E n = -f * (↑k+D.C w) := by
    unfold n w f
    rw [h₁,h₂]
    ring
  have htel : D.E (n+D.r)-D.E n =
      D.J (n+D.r) - 1 - (D.J (n-(D.s+D.t)) - D.C (n-(D.s+D.t))) +
      D.J (n-D.s) - D.J (n+D.r-D.s) := by
    have hx := D.shift (fun j => D.J j-D.C j) n
    unfold U at hx
    have hc : D.C (n+D.r) = 1 := by simpa [n] using (D.full _ hk).2
    obtain ⟨ht,ht'⟩ := D.full k (by omega)
    unfold E
    rw [show n-D.t = k*D.t by unfold n; ring,
        show n+D.r-D.t = k*D.t+D.r by unfold n; ring]
    linarith
  rw [htel] at hdiff
  have hj1 := D.jbin (n+D.r)
  have hj2 := D.jbin (n-(D.s+D.t))
  have hc2 := D.cbin (n-(D.s+D.t))
  have hj3 := D.jbin (n-D.s)
  have hj4 := D.jbin (n+D.r-D.s)
  have hw := D.cbin w
  rcases lt_or_gt_of_ne hf with hf | hf
  · have hb : 1*(↑k+D.C w) ≤ -f*(↑k+D.C w) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hk' : k ≤ 2 := by omega
    rcases hk'.eq_or_lt with h | h
    · subst k
      have hx : n-(D.s+D.t) < D.t := by
        unfold n; norm_num; have := D.hts; omega
      rw [D.initial _ hx] at hdiff
      omega
    · omega
  · have hb : -f*(↑k+D.C w) ≤ (-1)*(↑k+D.C w) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hk' : k ≤ 3 := by omega
    rcases hk'.eq_or_lt with h | h
    · subst k
      right; right
      rw [← show n-(D.s+D.t) = 3*D.t-D.s by unfold n; norm_num; ring]
      omega
    · unfold f at hf
      omega


theorem e_one {k : ℕ} (hk : k < D.d) (hp : 0 < k) (hne : D.e k ≠ 0)
    (prev : ∀ i < k, 0 < i → D.e i = 0) : k = 1 ∧ D.e 1 = 1 := by
  have hd (n : ℤ) (hn : n = k*D.t ∨ n = k*D.t+D.r) :
      D.J n - D.C n = D.e k * (D.F k (n-k*D.s)-D.F k (n-k*D.t)) := by
    rw [D.reverse,D.forward,← sum_sub_distrib,sum_eq_single_of_mem k
      (mem_range.mpr (by omega))]
    · ring
    · intro i hi hne
      rcases lt_or_gt_of_ne hne with h | h
      · by_cases hz : i = 0
        · simp [hz]
        · simp [prev i h (by omega)]
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      have hst := D.hts
      have ht := D.ht
      have hr := D.hr
      have hkr : (k:ℤ)+1 ≤ i := by omega
      have hl := mul_le_mul_of_nonneg_right hkr ht.le
      have hm := mul_le_mul_of_nonneg_right hkr (show 0 ≤ D.s by omega)
      have hx := mul_le_mul_of_nonneg_left hst.le (show 0 ≤ (k:ℤ) by omega)
      have hs := D.hs
      rw [D.neg i hi' _ (by rcases hn with h | h <;> linarith)]
      rcases hn with rfl | rfl
      · rw [D.neg i hi' _ (by linarith),mul_zero,sub_zero]
      · have hv : D.C ((k:ℤ)*D.t+D.r-i*D.t) = 0 := by
          rw [show (k:ℤ)*D.t+D.r-i*D.t = D.r-↑(i-k)*D.t by
            rw [Nat.cast_sub h.le]; ring,D.vanish _ (by omega)]
        rw [D.low i hi' _ (by linarith) (.inr hv),hv,mul_zero,sub_zero]
  have hx := mul_lt_mul_of_pos_left D.hts (show 0 < (k : ℤ) by omega)
  have h0 := hd _ (.inl rfl)
  have h1 := hd _ (.inr rfl)
  obtain ⟨hc,hc'⟩ := D.full k hk
  rw [hc,sub_self,D.f0 k hk.le,D.neg k hk.le _ (by omega)] at h0
  have hj := D.jbin (k*D.t)
  have he : D.e k = 1 := by omega
  rw [hc',add_sub_cancel_left,D.fr k hk.le,D.low k hk.le _ (by omega) (.inl (by nlinarith [D.hts])),he,one_mul] at h1
  have hj' := D.jbin (k*D.t+D.r)
  have hh := D.cbin (k*D.t+D.r-k*D.s)
  have hk' : k = 1 := by omega
  exact ⟨hk',hk' ▸ he⟩

end Profile
end Letac.AP
