module
public import Letac.AP.Delta

/-!
Arithmetic spacing makes the necessary signs follow from coefficients
one step below t. The calculation also treats t below the first gap.
-/
@[expose] public section
noncomputable section
namespace Letac.AP.Profile
open Finset
variable (D : Profile)

structure Local : Prop where
  nonzero : ∃ i, 0 < i ∧ i < D.d ∧ D.e i ≠ 0
  change : ∃ i, 0 < i ∧ i < D.d ∧ D.e i ≠ 1
  first : D.e 1 = 1 → D.F 1 D.t = 0
  row1 : ∀ i : ℕ, 0 < i → i ≤ D.p → D.F 0 (D.t+i*D.r) = 1
  row2 : D.e 1 = 1 → D.e 2 = 1 →
    ∀ i : ℕ, 0 < i → i ≤ D.p → D.F 0 (2*D.t+i*D.r) = 1
  binary : ∀ j < D.t, 0 ≤ D.F 1 j ∧ D.F 1 j ≤ 1
  apart : ∀ j < D.t, D.F 1 j = 1 → D.F 1 (j-D.r) = 0
  pos : D.e 1 = 1 → ∀ j < 2*D.t, 0 ≤ D.F 1 j
  off : D.F 1 (D.t-D.r) = 0

def K (n : ℤ) := D.J n-D.F 0 n

private theorem short (G : ℤ → ℤ) (z : ℤ) (hz : 0 < z)
    (hg : ∀ n, G n = ∑ i ∈ range (D.d+1), D.e i * D.F i (n-i*z))
    (n : ℤ) (k : ℕ) (hk : k ≤ D.d) (hn : n < (↑k+1)*z) :
    G n = ∑ i ∈ range (k+1), D.e i * D.F i (n-i*z) := by
  rw [hg]
  symm
  refine sum_subset (range_mono (by omega)) ?_
  intro i hi hx
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mem_range] at hx
  have hl := mul_le_mul_of_nonneg_right (show (k:ℤ)+1 ≤ i by omega) hz.le
  rw [D.neg _ hi' _ (by omega), mul_zero]

private theorem revU (g : ℤ → ℤ) (n : ℤ) :
    D.U g (n+(D.s+D.t)) = ∑ i ∈ range (D.p+1), g (n+i*D.r) := by
  unfold U
  refine sum_bij' (fun i _ => D.p-i) (fun i _ => D.p-i) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [mem_range]; omega
  · intro i hi; rw [mem_range]; omega
  · intro i hi; rw [mem_range] at hi; omega
  · intro i hi; rw [mem_range] at hi; omega
  · intro i hi
    rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hi)),sub_mul,D.endpt]
    congr 1
    omega

theorem K_nonpos (n : ℤ) (hk : D.K n = 0)
    (h : ∀ i : ℕ, 0 < i → i ≤ D.p → D.F 0 (n+i*D.r) = 1) :
    D.U D.K (n+(D.s+D.t)) ≤ 0 := by
  rw [D.revU]
  apply sum_nonpos
  intro i hi
  by_cases hz : i = 0
  · simp [hz,hk]
  rw [K,h i (by omega) (Nat.le_of_lt_succ (mem_range.mp hi))]
  exact sub_nonpos.mpr (D.jbin _).2

theorem K_sum (n : ℤ) :
    D.U D.K n = ∑ i ∈ range D.d, D.e (i+1) * D.F i (n-(↑i+1)*D.s) := by
  have hk (y : ℤ) : D.K y = ∑ i ∈ range D.d, D.e (i+1) * D.F (i+1) (y-(↑i+1)*D.s) := by
    rw [K,D.reverse,sum_range_succ']
    simp [D.e0]
  unfold U
  simp_rw [hk]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← D.recurs i (mem_range.mp hi),mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sub_right_comm]

theorem K_short (n : ℤ) (k : ℕ) (hk : k ≤ D.d) (hn : n < (↑k+1)*D.s) :
    D.U D.K n = ∑ i ∈ range k, D.e (i+1) * D.F i (n-(↑i+1)*D.s) := by
  rw [D.K_sum]
  symm
  refine sum_subset (range_mono hk) ?_
  intro i hi hx
  rw [mem_range] at hx
  have hh := D.hts
  have ht := D.ht
  have hl := mul_le_mul_of_nonneg_right (show (k:ℤ)+1 ≤ i+1 by omega)
    (show 0 ≤ D.s by omega)
  rw [D.neg _ (mem_range.mp hi).le _ (by omega),mul_zero]

theorem low2 (h : 2 ≤ D.d) (n : ℤ) (hn : n ≤ D.t) :
    D.F 2 n = D.F 1 n - D.F 1 (n-D.r) := by
  have hx := D.shift (D.F 2) (n-D.r)
  have ht := D.ht
  have hr := D.hr
  have hs := D.hts
  rw [sub_add_cancel,D.neg 2 h (n-D.r-(D.s+D.t)) (by omega),sub_zero] at hx
  unfold U at hx
  rw [show 2 = 1+1 by decide,D.recurs _ (by omega),D.recurs _ (by omega)] at hx
  exact hx.symm

theorem e2 (L : D.Local) (hd : 2 < D.d) (he : D.e 1 = 1) :
    D.e 2 = 1 ∧ D.F 1 (2*D.t-D.s) = 0 ∧ D.F 0 (2*D.t) = 0 ∧ D.K (2*D.t) = 0 := by
  have hs := D.hts
  have ht := D.ht
  have hsp : 0 < D.s := by omega
  have fk : D.K D.t = 0 := by
    have h := D.short D.J D.s hsp D.reverse D.t 0 (by omega) (by norm_num;omega)
    simp [K,h,D.e0]
  have hf := D.K_nonpos D.t fk L.row1
  rw [D.K_short _ 2 hd.le (by norm_num;omega)] at hf
  norm_num [sum_range_succ,D.e0,he] at hf
  rw [show D.t+(D.s+D.t)-D.s = 2*D.t by omega,
      show D.t+(D.s+D.t)-2*D.s = 2*D.t-D.s by omega] at hf
  have hg := D.short D.C D.t ht D.forward (2*D.t) 2 hd.le (by norm_num;omega)
  have hc : D.C (2*D.t) = 1 := by simpa using (D.full 2 hd).1
  norm_num [sum_range_succ,D.e0,he,hc,D.f0 _ hd.le] at hg
  rw [show 2*D.t-D.t = D.t by omega,L.first he] at hg
  have hj := D.short D.J D.s hsp D.reverse (2*D.t) 1 (by omega) (by norm_num;omega)
  norm_num [sum_range_succ,D.e0,he] at hj
  have hb := D.jbin (2*D.t)
  have ha := L.binary (2*D.t-D.s) (by omega)
  unfold K
  rcases (show D.F 1 (2*D.t-D.s) = 0 ∨ D.F 1 (2*D.t-D.s) = 1 by omega) with h | h <;>
    rw [h] at hf <;> omega


theorem low3 (L : D.Local) (hd : 3 < D.d) (he : D.e 1 = 1) :
    1 ≤ D.e 3 ∧ (D.e 3 = 1 → D.J (3*D.t-D.s)-D.C (3*D.t-D.s) ≤ 0) := by
  have hs := D.hts
  have ht := D.ht
  have hsp : 0 < D.s := by omega
  obtain ⟨he2,hz,hz0,hk⟩ := D.e2 L (by omega) he
  have hf := D.K_nonpos _ hk (L.row2 he he2)
  rw [D.K_short _ 3 hd.le (by norm_num;omega)] at hf
  norm_num [sum_range_succ,D.e0,he,he2] at hf
  rw [show 2*D.t+(D.s+D.t)-D.s = 3*D.t by omega,
      show 2*D.t+(D.s+D.t)-2*D.s = 3*D.t-D.s by omega,
      show 2*D.t+(D.s+D.t)-3*D.s = 3*D.t-2*D.s by omega] at hf
  have hg := D.short D.C D.t ht D.forward (3*D.t) 3 hd.le (by norm_num;omega)
  have hc : D.C (3*D.t) = 1 := by simpa using (D.full 3 hd).1
  norm_num [sum_range_succ,D.e0,he,he2,hc,D.f0 _ hd.le] at hg
  rw [show 3*D.t-D.t = 2*D.t by omega,show 3*D.t-2*D.t = D.t by omega,
      D.low2 (by omega) _ le_rfl,L.first he,L.off] at hg
  have hy : D.F 1 (2*D.t) ≤ 0 := by
    have hh := D.recurs 0 (by omega) (2*D.t)
    rw [hz0,sum_range_succ'] at hh
    simp only [Nat.cast_zero,zero_mul,sub_zero,Nat.zero_add] at hh
    have hx : 0 ≤ ∑ i ∈ range D.p, D.F 1 (2*D.t-↑(i+1)*D.r) := by
      apply sum_nonneg
      intro i hi
      apply L.pos he
      have hr := D.hr
      have : 0 < (↑(i+1):ℤ)*D.r := by positivity
      omega
    omega
  have hx := L.pos he (3*D.t-D.s) (by omega)
  have hw := D.low2 (by omega) (3*D.t-2*D.s) (by omega)
  have hb := L.binary (3*D.t-2*D.s) (by omega)
  have hr := D.hr
  have hb' := L.binary (3*D.t-2*D.s-D.r) (by omega)
  constructor
  · by_contra hn
    have hl := mul_le_mul_of_nonpos_left
      (show D.F 2 (3*D.t-2*D.s) ≤ 1 by omega) (show D.e 3 ≤ 0 by omega)
    omega
  intro he3
  rw [he3,one_mul] at hf
  have hj := D.short D.J D.s hsp D.reverse (3*D.t-D.s) 1 (by omega) (by norm_num;omega)
  have hc' := D.short D.C D.t ht D.forward (3*D.t-D.s) 1 (by omega) (by norm_num;omega)
  norm_num [sum_range_succ,D.e0,he] at hj hc'
  rw [show 3*D.t-D.s-D.s = 3*D.t-2*D.s by omega] at hj
  rw [show 3*D.t-D.s-D.t = 2*D.t-D.s by omega,hz] at hc'
  by_contra h
  have ha := L.apart (3*D.t-2*D.s) (by omega) (by omega)
  omega

theorem impossible (L : D.Local) : False := by
  classical
  have he : D.e 1 = 1 := by
    let I := L.nonzero
    obtain ⟨hp,hd,hne⟩ := Nat.find_spec I
    exact (D.e_one hd hp hne (fun i hi h => Classical.byContradiction fun hi' =>
      Nat.find_min I hi ⟨h,lt_trans hi hd,hi'⟩)).2
  let I := L.change
  obtain ⟨hp,hd,hne⟩ := Nat.find_spec I
  cases hx : Nat.find I with
  | zero => omega
  | succ k =>
    have prev (i : ℕ) (hi : i ≤ k) : D.e i = 1 := by
      by_cases hz : i = 0
      · rw [hz,D.e0]
      by_contra h
      exact Nat.find_min I (show i < Nat.find I by omega) ⟨by omega,by omega,h⟩
    rw [hx] at hd hne
    have hk : 1 ≤ k := by
      by_contra hl
      rw [show k = 0 by omega] at hne
      contradiction
    have he2 := (D.e2 L (by omega) he).1
    have hk' : 2 ≤ k := by
      by_contra hl
      rw [show k = 1 by omega] at hne
      contradiction
    obtain ⟨hl,hw⟩ := D.low3 L (by omega) he
    rcases D.bound hd (fun i hi => (prev (i+1) hi).trans (prev i hi.le).symm)
        (by rw [prev k le_rfl]; exact hne) with h | ⟨rfl,h⟩ | ⟨rfl,h⟩
    · omega
    · change D.e 3 < D.e 2 at h; omega
    · have := hw (prev 3 le_rfl)
      omega

end Letac.AP.Profile
