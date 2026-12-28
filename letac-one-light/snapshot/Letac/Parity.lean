module
public import Letac.Even
public import Letac.ParityStart
public import Letac.ParityEnd
import Letac.Pairing
import Letac.Translated

/-! Combining the parity arguments. -/
public section
noncomputable section
namespace Letac.One
open Finset Polynomial

theorem parity (D : One) (d e : Digit) (ds : List Digit) (hsep : separated d e)
    (hl : 3 ≤ d.len) (hr : d.stride = 2) (hr' : D.r = 2)
    (hw : 2*D.t+2 < (e.len:ℤ)*e.stride)
    (hp : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
      e.poly * (d.poly * (ds.map Digit.poly).prod)) : False := by
  have ht := D.ht
  obtain ⟨_,w,hmajor,hbin,hflat⟩ := D.extract_of_le d e ds hsep (by omega) hp
  let S : Strip := ⟨D,d,e,hsep,by omega,w,hmajor,hbin,hflat⟩
  have hodd : ¬ (2:ℤ) ∣ D.t := by
    rw [← hr]
    exact D.stride_not_dvd_of_room d e ds hsep hl (by omega) hp
  have hclear (x : ℤ) (hx : D.b x = 1) : S.Clear x :=
    D.grid_zeros d e ds hsep hl hp (Or.inl hx)
  have hc : S.Clear D.t := D.grid_zeros d e ds hsep hl hp (Or.inr rfl)
  have hfull (x : ℤ) (hx : 0 < x) (hxt : x < 2*D.t) (hx2 : 2 ∣ x)
      (hy : ∀ y : ℤ, 0 < y → y < x → 2 ∣ y → D.b y = 0) : D.b x ≠ 1 := by
    intro hb
    obtain ⟨j,hj⟩ := hx2
    have he : (j.toNat:ℤ)*d.stride = x := by
      rw [hr,Int.toNat_of_nonneg (by omega)]
      omega
    have hz (i : ℕ) (hi : 0 < i) (hij : i < j.toNat) : D.b ((i:ℤ)*d.stride) = 0 := by
      rw [hr]
      exact hy _ (by omega) (by omega) (by omega)
    rw [← he] at hb
    apply S.no_return_far hl (show 0 < j.toNat by omega) hz
      (show (j.toNat:ℤ)*d.stride < (e.len:ℤ)*e.stride by omega)
      (hclear _ hb) (Or.inl hb)
    · intro _
      change (j.toNat:ℤ)*d.stride+d.stride < (e.len:ℤ)*e.stride
      omega
    exact fun h => (h hb).elim
  have hz (x : ℤ) (hx : 0 < x) (hxt : x < D.t) : D.b x = 0 := by
    by_cases h : 2 ∣ x
    · obtain ⟨j,hj⟩ := h
      have he : (j.toNat:ℤ)*d.stride = x := by
        rw [hr,Int.toNat_of_nonneg (by omega)]
        omega
      have hh := D.no_early_multiple d e ds hsep hl hp j.toNat (by omega) (by omega) (by omega)
      rwa [he] at hh
    exact S.parity_zero hr hl (show D.t < (e.len:ℤ)*e.stride by omega) hc hclear
      (D.neg (D.t+2*d.stride-(e.len:ℤ)*e.stride) (by omega)) hx.le hxt
      (show 2 ∣ D.t-x by omega)
  obtain ⟨heven,hu,hval⟩ := D.even_finish hr' hodd hz hfull
  have hQ := e.hlen
  have hv := e.hstride
  obtain ⟨i,hi,hui⟩ := D.grid_member d e ds hp 1 1 (by omega) (by omega)
  simp only [Nat.cast_one,one_mul,hr] at hui
  have hprev : D.b (2*D.t-2-e.stride) = 0 := by
    rw [show 2*D.t-2-e.stride = 2*D.t-D.u i by omega]
    exact hu i hi (Nat.pos_of_ne_zero (by rintro rfl; rw [D.u0] at hui; omega))
  obtain ⟨j,hj,huj⟩ := D.grid_member d e ds hp (e.len-1) 0 (by omega) (by omega)
  simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_sub (show 1 ≤ e.len by omega),
    Nat.cast_one,sub_mul,one_mul] at huj
  have hj' : 1 < j := by
    have hlv := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ e.len by omega) hv.le
    have hr2 := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ d.len by omega) d.hstride.le
    unfold separated at hsep
    by_contra! hn
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · rw [D.u0] at huj; omega
    · rw [D.u1] at huj; omega
  have hgap := D.translated_upper D.b0 (by omega) hj' hj
  rw [D.u1,hr',huj,show D.t+0+2-((e.len:ℤ)*e.stride-e.stride) =
      D.t+2+e.stride-(e.len:ℤ)*e.stride by omega] at hgap
  exact S.parity_end hr hl hw heven hprev hval hgap (by
    change D.b (D.t+2) = D.a
    simpa only [hr'] using D.first_gap_mass)

end Letac.One
