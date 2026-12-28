module
public import Letac.Modular
import Letac.Early

/-! At the farther endpoint the upper block may wrap once. The only
extra coefficient needed is at t + 2r - N. -/
public section
noncomputable section
namespace Letac.One
open Finset Polynomial
variable (D : One)

theorem far_stride (d e : Digit) (ds : List Digit) (hsep : separated d e)
    (hl : 3 ≤ d.len) (hw : D.t < (e.len:ℤ)*e.stride)
    (hwrap : D.b (D.t+2*d.stride-(e.len:ℤ)*e.stride) = 0)
    (hp : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
      e.poly * (d.poly * (ds.map Digit.poly).prod)) : ¬ d.stride ∣ D.t := by
  classical
  rintro ⟨k,hk⟩
  have hk' : 0 < k := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos d.hstride.le h
    have := D.hr.trans D.ht
    omega
  have he : (k.toNat:ℤ)*d.stride = D.t := by
    rw [Int.toNat_of_nonneg hk'.le,mul_comm,← hk]
  have hr := d.hstride
  have hd := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ k.toNat by omega) hr.le
  rw [one_mul,he] at hd
  obtain ⟨_,w,hmajor,hbin,hflat⟩ := D.extract_of_le d e ds hsep hd hp
  let S : Strip := ⟨D,d,e,hsep,hd,w,hmajor,hbin,hflat⟩
  have ht := D.translated_diag D.b0 (by have := D.hr; omega)
  rw [add_zero] at ht
  have hm : ∃ j : ℕ, 0 < j ∧ j ≤ k.toNat ∧ D.b ((j:ℤ)*d.stride) ≠ 0 :=
    ⟨k.toNat,by omega,le_rfl,by rw [he,ht]; linarith [D.small]⟩
  let j := Nat.find hm
  obtain ⟨hj,hjk,hpos⟩ := Nat.find_spec hm
  change 0 < j at hj
  change j ≤ k.toNat at hjk
  let x := (j:ℤ)*d.stride
  change D.b x ≠ 0 at hpos
  have hx : x ≤ D.t := (mul_le_mul_of_nonneg_right
    (show (j:ℤ) ≤ k.toNat by omega) hr.le).trans he.le
  have hz (i : ℕ) (hi : 0 < i) (hij : i < j) : D.b ((i:ℤ)*d.stride) = 0 := by
    by_contra hn
    exact Nat.find_min hm hij ⟨hi,le_trans hij.le hjk,hn⟩
  have base : D.b x = 1 ∨ x = D.t := by
    rcases hx.eq_or_lt with h|h
    · exact Or.inr h
    · exact Or.inl ((D.binary h).resolve_left hpos)
  have hc : S.Clear x := D.grid_zeros d e ds hsep hl hp base
  have hp' : D.b x = 1 ∨ D.b x = 1-D.a := base.imp_right (fun h => Eq.trans (congrArg D.b h) ht)
  apply S.no_return_far hl hj hz (show x < (e.len:ℤ)*e.stride by omega) hc hp'
  · intro hb
    change D.b x = 1 at hb
    have hj' : j < k.toNat := by
      apply lt_of_le_of_ne hjk
      intro hh
      have h : x = D.t := by unfold x; rw [hh,he]
      rw [h,ht] at hb
      linarith [D.ha]
    have hle : x+d.stride ≤ D.t := by
      have h := mul_le_mul_of_nonneg_right (show (j:ℤ)+1 ≤ k.toNat by omega) hr.le
      rw [add_mul,one_mul,he] at h
      exact h
    exact hle.trans_lt hw
  · intro h
    change D.b (x+2*d.stride-(e.len:ℤ)*e.stride) = 0
    rwa [base.resolve_left h]

end Letac.One
