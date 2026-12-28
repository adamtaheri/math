module
public import Letac.Product
import Mathlib.Algebra.Polynomial.Coeff

/-!
The first positive exponent determines the first stride. The least
missing positive multiple of this stride determines the first length.
Cancel the first factor and repeat.
-/
@[expose] public section
noncomputable section
namespace Letac
open Finset Polynomial

namespace Digit
private theorem stride_pos (d : Digit) : 0 < d.stride.toNat := by
  have := d.hstride
  omega

private theorem coeff_cons (d : Digit) (ds : List Digit) (n : ℕ) :
    (((d :: ds).map poly).prod).coeff n = ∑ i ∈ range d.len,
      if i * d.stride.toNat ≤ n then
        ((ds.map poly).prod).coeff (n - i * d.stride.toNat) else 0 := by
  rw [List.map_cons, List.prod_cons, poly, sum_mul]
  change lcoeff ℤ n _ = _
  rw [map_sum]
  simp only [lcoeff_apply, coeff_X_pow_mul']

private theorem bound {d e : Digit} (hs : separated d e) :
    d.len * d.stride.toNat < e.stride.toNat := by
  unfold separated at hs
  have := d.hstride
  rw [← Int.toNat_natCast d.len, ← Int.toNat_mul (by omega) this.le]
  have := e.hstride
  omega

variable {d e : Digit} {ds es : List Digit}

private theorem below_stride {n : ℕ} (hn : n < d.stride.toNat) :
    (((d :: ds).map poly).prod).coeff n = ((ds.map poly).prod).coeff n := by
  rw [coeff_cons, sum_eq_single_of_mem 0 (mem_range.mpr (by have := d.hlen; omega))]
  · simp
  · intro i _ hi
    have := Nat.mul_le_mul_right d.stride.toNat (show 1 ≤ i by omega)
    rw [one_mul] at this
    rw [ite_eq_right (by omega)]

theorem initial (hd : (d :: ds).IsChain separated) {n : ℕ} (hn : n < d.stride.toNat) :
    (((d :: ds).map poly).prod).coeff n = if n = 0 then 1 else 0 := by
  induction ds generalizing d with
  | nil => rw [below_stride hn, List.map_nil, List.prod_nil, coeff_one]
  | cons e es ih =>
    obtain ⟨hs, he⟩ := List.isChain_cons_cons.mp hd
    have hl : 1 ≤ d.len := by have := d.hlen; omega
    have := Nat.mul_le_mul_right d.stride.toNat hl
    rw [one_mul] at this
    rw [below_stride hn]
    exact ih he ((hn.trans_le this).trans (bound hs))

private theorem multiple (hd : (d :: ds).IsChain separated) {k : ℕ} (hk : k ≤ d.len) :
    (((d :: ds).map poly).prod).coeff (k * d.stride.toNat) = if k < d.len then 1 else 0 := by
  have ht (n : ℕ) (hn : n ≤ k * d.stride.toNat) :
      ((ds.map poly).prod).coeff n = if n = 0 then 1 else 0 := by
    cases ds with
    | nil => simp [coeff_one]
    | cons e es =>
      obtain ⟨hs, he⟩ := List.isChain_cons_cons.mp hd
      exact initial he (lt_of_le_of_lt (hn.trans (Nat.mul_le_mul_right _ hk)) (bound hs))
  rw [coeff_cons]
  have eq := Finset.sum_ite_eq' (range d.len) k (fun _ => (1 : ℤ))
  simp only [mem_range] at eq
  rw [← eq]
  apply sum_congr rfl
  intro i _
  rw [ht _ (Nat.sub_le _ _)]
  by_cases hi : i = k
  · simp [hi]
  · have hne := mt (Nat.mul_left_inj d.stride_pos.ne').mp hi
    split_ifs <;> omega

private theorem first (hd : (d :: ds).IsChain separated) :
    (((d :: ds).map poly).prod).coeff d.stride.toNat = 1 := by
  have h : 1 < d.len := d.hlen
  simpa [h] using multiple hd h.le

private theorem ne_one (hd : (d :: ds).IsChain separated) :
    ((d :: ds).map poly).prod ≠ 1 := by
  intro h
  have := first hd
  rw [h, coeff_one, ite_eq_right d.stride_pos.ne'] at this
  contradiction

private theorem stride_le (hd : (d :: ds).IsChain separated) (he : (e :: es).IsChain separated)
    (h : ((d :: ds).map poly).prod = ((e :: es).map poly).prod) :
    e.stride.toNat ≤ d.stride.toNat := by
  by_contra! hn
  have := first hd
  rw [h, initial he hn, ite_eq_right d.stride_pos.ne'] at this
  contradiction

private theorem length_le (hd : (d :: ds).IsChain separated) (he : (e :: es).IsChain separated)
    (h : ((d :: ds).map poly).prod = ((e :: es).map poly).prod)
    (hr : d.stride.toNat = e.stride.toNat) : e.len ≤ d.len := by
  by_contra! hn
  have := multiple hd le_rfl
  rw [h, hr, multiple he hn.le, ite_eq_left hn, ite_eq_right (lt_irrefl _)] at this
  contradiction

private theorem poly_ne_zero (d : Digit) : d.poly ≠ 0 := by
  have h := first (List.isChain_singleton (R := separated) d)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
  intro he
  rw [he, coeff_zero] at h
  contradiction

/-- The product of a chain of strictly separated progression factors
determines the whole ordered list, including lengths and strides. -/
theorem unique (hd : ds.IsChain separated) (he : es.IsChain separated)
    (h : (ds.map poly).prod = (es.map poly).prod) : ds = es := by
  induction ds generalizing es with
  | nil =>
    cases es with
    | nil => rfl
    | cons e es => exact (ne_one he h.symm).elim
  | cons d ds ih =>
    cases es with
    | nil => exact (ne_one hd h).elim
    | cons e es =>
      have hr := le_antisymm (stride_le he hd h.symm) (stride_le hd he h)
      have hl := le_antisymm (length_le he hd h.symm hr.symm) (length_le hd he h hr)
      have hde : d = e := by
        cases d
        cases e
        simp only [mk.injEq]
        constructor <;> simp at * <;> omega
      subst e
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons] at h
      exact congrArg (d :: ·) (ih hd.tail he.tail (mul_left_cancel₀ d.poly_ne_zero h))

end Digit
end Letac
