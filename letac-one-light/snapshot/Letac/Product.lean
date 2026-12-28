module
public import Letac.Classification
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Prime.Basic

/-! Explicit product of finite geometric series, and the prime case. -/
@[expose] public section
noncomputable section
namespace Letac
open Finset Polynomial

structure Digit where
  len : ℕ
  stride : ℤ
  hlen : 2 ≤ len
  hstride : 0 < stride

def Digit.poly (d : Digit) : Polynomial ℤ :=
  ∑ i ∈ range d.len, X ^ (i*d.stride.toNat)

def separated (d e : Digit) := (d.len:ℤ)*d.stride < e.stride

private theorem blocks (f : ℕ → Polynomial ℤ) (q L : ℕ) :
    (∑ i ∈ range (q*L), f i) = ∑ j ∈ range q, ∑ k ∈ range L, f (j*L+k) := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

theorem Layers.factor {u : ℕ → ℤ} {p : ℕ} (h : Layers u p)
    (hn : ∀ i ≤ p, 0 ≤ u i) :
    ∃ (d : Digit) (ds : List Digit), d.stride = u 1 ∧ (ds = [] → ∀ i ≤ p, u i = (i:ℤ)*u 1) ∧
      (d::ds).IsChain separated ∧ ((d::ds).map Digit.len).prod = p+1 ∧
      (∑ i ∈ range (p+1), (X : Polynomial ℤ) ^ (u i).toNat) =
        ((d::ds).map Digit.poly).prod := by
  induction h with
  | @last u p hp h0 hr hs =>
    let d : Digit := ⟨p+1,u 1,by omega,hr⟩
    have ha (i : ℕ) (hi : i ≤ p) : u i = (i:ℤ)*u 1 := by
      induction i with
      | zero => simpa using h0
      | succ i ih =>
        rw [hs _ hi, ih (by omega), Nat.cast_succ,add_mul,one_mul]
    refine ⟨d,[],rfl,fun _ => ha,List.isChain_singleton _,by simp [d],?_⟩
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,Digit.poly,d]
    refine sum_congr rfl fun i hi => ?_
    rw [ha _ (Nat.le_of_lt_succ (mem_range.mp hi)),Int.toNat_mul (by omega) hr.le,
      Int.toNat_natCast]
  | @split u p L q hl hq size hr runs gap _ ih =>
    have hm (j : ℕ) (hj : j ≤ q) : 0 ≤ u (j*L) := by
      have := Nat.mul_le_mul_right L hj
      rw [Nat.succ_mul] at size
      exact hn _ (by omega)
    obtain ⟨e,es,he,-,hec,hes,hep⟩ := ih hm
    let d : Digit := ⟨L,u 1,hl,hr⟩
    refine ⟨d,e::es,rfl,by simp,List.isChain_cons_cons.mpr ⟨?_,hec⟩,?_,?_⟩
    · have hgap := gap 0 hq
      change (L:ℤ)*u 1 < e.stride
      rw [he]
      have := hm 0 (by omega)
      exact lt_of_le_of_lt (le_add_of_nonneg_left this) hgap
    · rw [List.map_cons,List.prod_cons,hes, size,Nat.mul_comm]
    · rw [List.map_cons,List.prod_cons,← hep, mul_comm, size, blocks, Digit.poly,sum_mul_sum]
      refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      have hp : 0 ≤ (k:ℤ)*u 1 := mul_nonneg (by omega) hr.le
      rw [runs _ hj' _ (mem_range.mp hk),Int.toNat_add (hm _ hj') hp,
        Int.toNat_mul (by omega) hr.le, Int.toNat_natCast, pow_add]

theorem Layers.prime {u : ℕ → ℤ} {p : ℕ} (h : Layers u p) (hp : Nat.Prime (p+1)) :
    ∀ i < p, u (i+1) = u i + u 1 := by
  cases h with
  | last _ _ _ hs => exact hs
  | @split _ _ L q hl hq size _ _ _ _ =>
    have hd : L ∣ p+1 := ⟨q+1,by rw [Nat.mul_comm]; exact size⟩
    have he := (hp.dvd_iff_eq (by omega : L ≠ 1)).mp hd
    have := Nat.mul_le_mul_right L (by omega : 2 ≤ q+1)
    omega
end Letac
