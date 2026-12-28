module
public import Letac.Return
public import Letac.Grid
import Letac.Early

/-! A divisibility obstruction obtained by ruling out the first positive
partner coefficient on the lower progression up to the light offset. -/
public section
noncomputable section
namespace Letac.One
open Finset Polynomial
variable (D : One)

/-- The argument only needs room for two more lower steps after the
tested offset in the upper progression. -/
theorem no_early_multiple (d e : Digit) (ds : List Digit) (hsep : separated d e)
    (hl : 3 ≤ d.len)
    (hp : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
      e.poly * (d.poly * (ds.map Digit.poly).prod))
    (k : ℕ) (hk : 0 < k) (ht : (k:ℤ)*d.stride ≤ D.t)
    (hw : (k:ℤ)*d.stride + 2*d.stride < (e.len:ℤ)*e.stride) :
    D.b ((k:ℤ)*d.stride) = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hd : d.stride ≤ D.t := by
      have h := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ k by omega) d.hstride.le
      rw [one_mul] at h
      exact h.trans ht
    obtain ⟨_,w,hmajor,hbin,hflat⟩ := D.extract_of_le d e ds hsep hd hp
    let S : Strip := ⟨D,d,e,hsep,hd,w,hmajor,hbin,hflat⟩
    have hz (j : ℕ) (hj : 0 < j) (hjk : j < k) : D.b ((j:ℤ)*d.stride) = 0 := by
      have h := mul_le_mul_of_nonneg_right (show (j:ℤ) ≤ k by omega) d.hstride.le
      exact ih j hjk hj (h.trans ht) (by omega)
    by_contra hne
    have hx : D.b ((k:ℤ)*d.stride) = 1 ∨ (k:ℤ)*d.stride = D.t := by
      rcases ht.eq_or_lt with he|h
      · exact Or.inr he
      · exact Or.inl ((D.binary h).resolve_left hne)
    apply S.no_return hl hk hz hw (D.grid_zeros d e ds hsep hl hp hx)
    rcases hx with h|h
    · exact Or.inl h
    right
    change D.b ((k:ℤ)*d.stride) = 1-D.a
    rw [h]
    simpa using D.translated_diag D.b0 (by have := D.hr; omega)

theorem stride_not_dvd_of_room (d e : Digit) (ds : List Digit) (hsep : separated d e)
    (hl : 3 ≤ d.len) (hw : D.t + 2*d.stride < (e.len:ℤ)*e.stride)
    (hp : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
      e.poly * (d.poly * (ds.map Digit.poly).prod)) : ¬ d.stride ∣ D.t := by
  rintro ⟨k,hk⟩
  have hk' : 0 < k := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos d.hstride.le h
    have := D.hr.trans D.ht
    omega
  have he : (k.toNat:ℤ)*d.stride = D.t := by
    rw [Int.toNat_of_nonneg hk'.le,mul_comm,← hk]
  have hz := D.no_early_multiple d e ds hsep hl hp k.toNat (by omega) he.le (by omega)
  have hb := D.translated_diag D.b0 (by have := D.hr; omega)
  rw [he] at hz
  rw [add_zero,hz] at hb
  linarith only [hb,D.small]

/-- Use the nearer endpoint and an upper progression whose width exceeds
the unit span. These inequalities guarantee room for the two extra steps. -/
theorem stride_not_dvd (d e : Digit) (ds : List Digit) (hsep : separated d e)
    (hl : 3 ≤ d.len) (hm : D.u D.p < (e.len:ℤ)*e.stride) (ht : 2*D.t ≤ D.u D.p)
    (hp : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
      e.poly * (d.poly * (ds.map Digit.poly).prod)) : ¬ d.stride ∣ D.t := by
  apply D.stride_not_dvd_of_room d e ds hsep hl _ hp
  have hr := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ d.len by omega) d.hstride.le
  have hv := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ e.len by exact_mod_cast e.hlen) e.hstride.le
  unfold separated at hsep
  omega

end Letac.One
