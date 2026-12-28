module
public import Letac.Block
import Letac.Early

/-!
Extract two geometric factors from a unit indicator in any order.
The remaining factors act on the partner in the unit terms only.
-/
public section
noncomputable section
namespace Letac
open Finset Polynomial

namespace One

/-- Apply a polynomial as a finite sum of translates. -/
private def sample (f : ℤ → ℝ) (n : ℤ) : ℤ[X] →+ ℝ where
  toFun P := P.sum fun k c => (c : ℝ) * f (n - (k : ℤ))
  map_zero' := by simp
  map_add' P Q := Polynomial.sum_add_index P Q _ (by simp) (by simp [add_mul])

private theorem sample_monomial (f : ℤ → ℝ) (n : ℤ) (k : ℕ) (c : ℤ) :
    sample f n (monomial k c) = (c : ℝ) * f (n - (k : ℤ)) := by
  exact Polynomial.sum_monomial_index c (fun k c => (c : ℝ) * f (n - (k : ℤ))) (by simp)

private theorem sample_shift (f : ℤ → ℝ) (n : ℤ) (k : ℕ) (P : ℤ[X]) :
    sample f n (X^k * P) = sample f (n-k) P := by
  induction P using Polynomial.induction_on' with
  | add _ _ hp hq => rw [mul_add, map_add, map_add, hp, hq]
  | monomial i a =>
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul,
        sample_monomial, sample_monomial, Nat.cast_add, sub_add_eq_sub_sub]

def spread (ds : List Digit) (f : ℤ → ℝ) (n : ℤ) : ℝ :=
  sample f n (ds.map Digit.poly).prod

theorem spread_same {ds es : List Digit}
    (h : (ds.map Digit.poly).prod = (es.map Digit.poly).prod)
    (f : ℤ → ℝ) (n : ℤ) :
    spread ds f n = spread es f n := by
  rw [spread,spread,h]

theorem spread_nil (f : ℤ → ℝ) (n : ℤ) : spread [] f n = f n := by
  rw [spread, List.map_nil, List.prod_nil, ← pow_zero (X : ℤ[X]),
    X_pow_eq_monomial, sample_monomial]
  simp

theorem spread_cons (d : Digit) (ds : List Digit) (f : ℤ → ℝ) (n : ℤ) :
    spread (d :: ds) f n = block d.stride d.len (spread ds f) n := by
  rw [spread, List.map_cons, List.prod_cons, Digit.poly, sum_mul, map_sum, block]
  refine sum_congr rfl fun k _ => ?_
  rw [sample_shift, Nat.cast_mul, Int.toNat_of_nonneg d.hstride.le]
  rfl

theorem spread_le (ds : List Digit) {f : ℤ → ℝ} (hf : ∀ j, 0 ≤ f j) (n : ℤ) :
    f n ≤ spread ds f n := by
  induction ds generalizing n with
  | nil => rw [spread_nil]
  | cons d ds ih =>
    rw [spread_cons, block]
    have h := single_le_sum (f := fun k : ℕ => spread ds f (n-(k:ℤ)*d.stride))
      (fun _ _ => (hf _).trans (ih _))
      (show 0 ∈ range d.len from mem_range.mpr (by have := d.hlen; omega))
    exact (ih n).trans (by simpa using h)

variable (D : One)

theorem spread_low (ds : List Digit) (n : ℤ) (hn : n < D.t) :
    spread ds D.b n = 0 ∨ 1 ≤ spread ds D.b n := by
  induction ds generalizing n with
  | nil =>
    rw [spread_nil]
    exact (D.binary hn).imp_right Eq.ge
  | cons d ds ih =>
    rw [spread_cons, block]
    by_cases hu : 1 ≤ ∑ k ∈ range d.len, spread ds D.b (n-(k:ℤ)*d.stride)
    · exact Or.inr hu
    left
    refine sum_eq_zero fun k hk => ?_
    have hk0 : 0 ≤ (k:ℤ)*d.stride := mul_nonneg (by omega) d.hstride.le
    apply (ih _ (show n-(k:ℤ)*d.stride < D.t by omega)).resolve_right
    intro h
    exact hu (h.trans (single_le_sum (f := fun i : ℕ => spread ds D.b (n-(i:ℤ)*d.stride))
      (fun _ _ => (D.bn _).trans (spread_le ds D.bn _)) hk))

theorem spread_eq (ds : List Digit)
    (hpoly : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
      (ds.map Digit.poly).prod) (f : ℤ → ℝ) (n : ℤ) :
    spread ds f n = ∑ i ∈ range (D.p+1), f (n-D.u i) := by
  rw [spread, ← hpoly, map_sum]
  refine sum_congr rfl fun i hi => ?_
  have hu : 0 ≤ D.u i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h,D.u0]
    · exact D.hr.le.trans (D.ub (Nat.le_of_lt_succ (mem_range.mp hi)) h)
  rw [X_pow_eq_monomial, sample_monomial, Int.toNat_of_nonneg hu, Int.cast_one, one_mul]

/-- The exponents of the selected rectangular array occur among the units. -/
theorem grid_member (d e : Digit) (ds : List Digit)
    (hpoly : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
      e.poly * (d.poly * (ds.map Digit.poly).prod))
    (i j : ℕ) (hi : i < e.len) (hj : j < d.len) :
    ∃ k ≤ D.p, D.u k = (i:ℤ)*e.stride + (j:ℤ)*d.stride := by
  let n := (i:ℤ)*e.stride + (j:ℤ)*d.stride
  let f (z : ℤ) : ℝ := if z = 0 then 1 else 0
  have hf (z : ℤ) : 0 ≤ f z := by unfold f; split <;> norm_num
  have hstep (a : Digit) (l : List Digit) (z : ℤ) (k : ℕ) (hk : k < a.len) :
      spread l f (z-(k:ℤ)*a.stride) ≤ spread (a::l) f z := by
    rw [spread_cons, block]
    exact single_le_sum (f := fun m : ℕ => spread l f (z-(m:ℤ)*a.stride))
      (fun _ _ => (hf _).trans (spread_le l hf _)) (mem_range.mpr hk)
  have hlo : 1 ≤ spread (e::d::ds) f n := by
    refine le_trans ?_ (hstep e _ n i hi)
    refine le_trans ?_ (hstep d _ _ j hj)
    rw [show n-(i:ℤ)*e.stride-(j:ℤ)*d.stride = 0 by unfold n; omega]
    simpa [f] using spread_le ds hf 0
  have heq : (∑ k ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u k).toNat) =
      ((e::d::ds).map Digit.poly).prod := by
    simpa only [List.map_cons, List.prod_cons] using hpoly
  by_contra! h
  have hz : spread (e::d::ds) f n = 0 := by
    rw [D.spread_eq _ heq]
    refine sum_eq_zero fun k hk => ?_
    have := h k (Nat.le_of_lt_succ (mem_range.mp hk))
    unfold f n
    rw [ite_eq_right (by omega)]
  rw [hz] at hlo
  norm_num at hlo

/-- A rectangular convolution obtained by extracting any two separated digits.
Every residual unit sum is bounded by the full mass, so its early values
are still binary. The light summand is unchanged. -/
theorem extracted (d e : Digit) (ds : List Digit) (_hsep : separated d e)
    (_ht : d.stride ≤ D.t)
    (hpoly : (∑ i ∈ range (D.p+1), (X : Polynomial ℤ) ^ (D.u i).toNat) =
      e.poly * (d.poly * (ds.map Digit.poly).prod)) :
    (∀ i, D.b i ≤ spread ds D.b i) ∧
      (∀ i, i < D.t → spread ds D.b i = 0 ∨ spread ds D.b i = 1) ∧
      ∀ n, block e.stride e.len (block d.stride d.len (spread ds D.b)) n +
        D.a * D.b (n-D.t) ∈ ({0,1} : Set ℝ) := by
  have heq : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
      ((e::d::ds).map Digit.poly).prod := by
    simpa only [List.map_cons, List.prod_cons] using hpoly
  refine ⟨spread_le _ D.bn, ?_, ?_⟩
  · intro n hn
    apply (D.spread_low ds n hn).imp_right
    intro h
    have hb (k : ℤ) : 0 ≤ spread ds D.b k := (D.bn _).trans (spread_le _ D.bn _)
    have ha : spread ds D.b n ≤ spread (e::d::ds) D.b n := by
      have hs := spread_le [e,d] hb n
      have hc (l : List Digit) (f : ℤ → ℝ) : spread (d::l) f =
          block d.stride d.len (spread l f) := funext (spread_cons d l f)
      have hnul : spread [] (spread ds D.b) = spread ds D.b := funext (spread_nil _)
      simpa only [spread_cons, hc, hnul] using hs
    rw [D.spread_eq _ heq] at ha
    exact le_antisymm (ha.trans ((le_add_of_nonneg_right
      (mul_nonneg D.ha.le (D.bn (n-D.t)))).trans (D.mass_le n))) h
  · intro n
    have hm := D.flat n
    rw [← D.spread_eq _ heq, spread_cons, show spread (d::ds) D.b =
      block d.stride d.len (spread ds D.b) from funext (spread_cons d ds D.b)] at hm
    exact hm

theorem extract_of_le (d e : Digit) (ds : List Digit) (_hsep : separated d e)
    (ht : d.stride ≤ D.t)
    (hpoly : (∑ i ∈ range (D.p+1), (X : Polynomial ℤ) ^ (D.u i).toNat) =
      e.poly * (d.poly * (ds.map Digit.poly).prod)) :
    d.stride ≤ D.t ∧ ∃ w : ℤ → ℝ, (∀ i, D.b i ≤ w i) ∧
      (∀ i, i < D.t → w i = 0 ∨ w i = 1) ∧
      ∀ n, block e.stride e.len (block d.stride d.len w) n + D.a * D.b (n-D.t) ∈
        ({0,1} : Set ℝ) := by
  exact ⟨ht,spread ds D.b,D.extracted d e ds _hsep ht hpoly⟩

/-- For the orientation farther from the origin, the stride bound is automatic. -/
theorem extract (d e : Digit) (ds : List Digit) (hsep : separated d e)
    (ht : D.u D.p ≤ 2*D.t)
    (hpoly : (∑ i ∈ range (D.p+1), (X : Polynomial ℤ) ^ (D.u i).toNat) =
      e.poly * (d.poly * (ds.map Digit.poly).prod)) :
    d.stride ≤ D.t ∧ ∃ w : ℤ → ℝ, (∀ i, D.b i ≤ w i) ∧
      (∀ i, i < D.t → w i = 0 ∨ w i = 1) ∧
      ∀ n, block e.stride e.len (block d.stride d.len w) n + D.a * D.b (n-D.t) ∈
        ({0,1} : Set ℝ) := by
  apply D.extract_of_le d e ds hsep _ hpoly
  obtain ⟨i,hi,hu⟩ := D.grid_member d e ds hpoly 1 0 e.hlen (by have := d.hlen; omega)
  simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero] at hu
  have : e.stride ≤ D.u D.p := by
    rw [← hu]
    rcases hi.eq_or_lt with h|h
    · rw [h]
    · have := D.sep h le_rfl
      have := D.hr
      omega
  have hl : (2:ℤ) ≤ d.len := by exact_mod_cast d.hlen
  have := mul_le_mul_of_nonneg_right hl d.hstride.le
  unfold separated at hsep
  omega

end One
end Letac
