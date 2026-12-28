module
public import Letac.FirstCycle
import Letac.Early

/-! The first two steps for a binary initial progression. -/
public section
noncomputable section
namespace Letac
open Finset Polynomial

/-- A full previous window and a positive term of the current one
exclude a unit on the light shift. -/
private theorem Strip.no_pair_step (S : Strip)
    {x : ℤ} (hx : x < S.v) (hxr : x+S.r < S.N) (hb : S.D.b x = 1)
    (hv : S.D.b (x+S.v) = 0)
    (h0 : S.D.b (x+S.v+S.r) = 0) (h1 : S.D.b (x+S.r) = 0)
    (h2 : S.D.b (x+S.v+S.r-S.N) = 0)
    (hprev : 1 ≤ S.W (S.D.t+(x-S.r)))
    (hpos : 0 < S.D.b (S.D.t+x)) : False := by
  have hr := S.hr
  have hv' : 0 < S.v := S.e.hstride
  have hw : 2*S.v ≤ S.N := mul_le_mul_of_nonneg_right
    (show (2:ℤ) ≤ S.e.len by exact_mod_cast S.e.hlen) hv'.le
  have ha : 0 < S.D.b x := by rw [hb]; norm_num
  have hup := (S.pair_values (x:=x) (by omega) ha
    (S.D.neg _ (by omega)) hv (S.D.neg _ (by omega))).2.2
  have hu (n : ℤ) : S.w (n-S.r) ≤ S.W n :=
    le_trans (le_add_of_nonneg_left (S.wn n)) (S.next n)
  have hz := S.empty_flux (x:=x) (u:=S.r) (by omega)
    (le_antisymm (S.bound _) hprev) hup h0 h1 h2 (S.D.neg _ (by omega)) hu
  have h := hu (S.D.t+(x+S.r))
  rw [hz,← add_assoc,add_sub_cancel_right] at h
  exact (not_le.mpr (hpos.trans_le (S.major _))) h

namespace One
variable (D : One)

theorem binary_cycle_two (d e : Digit) (ds : List Digit)
    (hc : (d::e::ds).IsChain separated) (hr : d.stride = D.r)
    (hl : d.len = 2) (ha : D.a < 1/2)
    (hp : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
      ((d::e::ds).map Digit.poly).prod) :
    D.b (2*D.r) = 0 ∧ D.b (D.t+2*D.r) = 1-D.a := by
  have hsep := (List.isChain_cons_cons.mp hc).1
  have hgrid : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
      e.poly * (d.poly * (ds.map Digit.poly).prod) := by
    simp only [List.map_cons,List.prod_cons] at hp
    rw [hp,mul_left_comm]
  have hd : d.stride ≤ D.t := by rw [hr]; exact D.ht.le
  obtain ⟨hmajor,hbin,hflat⟩ := D.extracted d e ds hsep hd hgrid
  let S : Strip := ⟨D,d,e,hsep,hd,spread ds D.b,hmajor,hbin,hflat⟩
  have hsr : S.r = D.r := hr
  have hsv : S.v = e.stride := rfl
  have hsn : S.N = (e.len:ℤ)*e.stride := rfl
  have hpos := D.hr
  have ht := D.ht
  have he : 2*D.r < e.stride := by simpa [separated,hl,hr] using hsep
  have hn := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ e.len by exact_mod_cast e.hlen)
    e.hstride.le
  have hm := D.grid_member d e ds hgrid
  have he2 := e.hlen
  obtain ⟨j,hj,hvj⟩ := hm 1 0 (by omega) (by omega)
  simp only [Nat.cast_one,Nat.cast_zero,zero_mul,one_mul,add_zero] at hvj
  obtain ⟨k,hk,hvk⟩ := hm 1 1 (by omega) (by omega)
  simp only [Nat.cast_one,one_mul,hr] at hvk
  obtain ⟨l,hℓ,hvl⟩ := hm (e.len-1) 0 (by omega) (by omega)
  rw [Nat.cast_sub (by omega),Nat.cast_one,sub_mul,one_mul,Nat.cast_zero,zero_mul,add_zero] at hvl
  have no (x : ℤ) (hx : x ≤ 2*D.r) (hb : D.b x = 1)
      (hprev : 1 ≤ S.W (D.t+(x-D.r))) (hbig : 0 < D.b (D.t+x)) : False := by
    have hu (i : ℕ) (hi : i ≤ D.p) (hp : 0 < D.u i) : D.b (x+D.u i) = 0 := by
      simpa [D.u0] using D.unit_zero hb hi (Nat.zero_le _)
        (show i ≠ 0 by intro h; rw [h,D.u0] at hp; omega)
    have hv : D.b (x+e.stride) = 0 := hvj ▸ hu j hj (by omega)
    have hvr := hu k hk (by omega)
    rw [hvk, ← add_assoc] at hvr
    have hu1 := hu 1 D.hp (by rw [D.u1]; omega)
    rw [D.u1] at hu1
    have hh := D.unit_zero hb D.hp hℓ (show 1 ≠ l by
      intro h; rw [←h,D.u1] at hvl; omega)
    rw [D.u1,hvl,show x+D.r-((e.len:ℤ)*e.stride-e.stride) =
        x+e.stride+D.r-(e.len:ℤ)*e.stride by omega] at hh
    exact S.no_pair_step (x:=x) (by omega) (by omega) hb hv
      (by rw [hsr]; exact hvr) (by rw [hsr]; exact hu1)
      (by rw [hsr]; exact hh) (by rw [hsr]; exact hprev) hbig
  have hw : D.b (2*D.r-D.t) = 0 := by
    apply (D.binary (by omega)).resolve_right
    intro hb
    apply no _ (by omega) hb
    · rw [show D.t+(2*D.r-D.t-D.r) = D.r by omega]
      have h := S.next D.r
      rw [hsr,sub_self] at h
      have h' : D.b 0 ≤ S.w 0 := S.major _
      rw [D.b0] at h'
      linarith only [h,h',S.wn D.r]
    · rw [D.translated_diag hb (by omega)]
      exact sub_pos.mpr D.small
  have hb := D.low_binary (by omega : 2*D.r-D.t < D.r) hw
  rw [show D.t+(2*D.r-D.t) = 2*D.r by omega] at hb
  have ht0 : D.b D.t = 1-D.a := by simpa using D.translated_diag D.b0 (by omega)
  have ht1 : D.b (D.t+D.r) = D.a := by
    simpa [D.u0,D.u1] using D.translated D.b0 (by omega) D.hp (by decide : 0 < 1)
  let F := spread (e::ds) D.b
  have eq (n : ℤ) : F n + F (n-D.r) + D.a * D.b (n-D.t) ∈ ({0,1} : Set ℝ) := by
    have h := D.flat n
    rw [← D.spread_eq _ hp,spread_cons,hr,hl] at h
    simpa [block,Finset.sum_range_succ,F] using h
  have ge (n : ℤ) : D.b n ≤ F n := spread_le _ D.bn _
  have hnF (n : ℤ) : 0 ≤ F n := (D.bn n).trans (ge _)
  have h1 : F (D.t+D.r) = D.a := by
    have h := eq (D.t+D.r)
    rw [add_sub_cancel_right,add_sub_cancel_left] at h
    have hle : F (D.t+D.r) + F D.t + D.a * D.b D.r ≤ 1 := by
      rcases (show F (D.t+D.r) + F D.t + D.a * D.b D.r = 0 ∨
          F (D.t+D.r) + F D.t + D.a * D.b D.r = 1 from h) with h|h <;> linarith only [h]
    linarith only [hle,ge (D.t+D.r),ge D.t,ht0,ht1,mul_nonneg D.ha.le (D.bn D.r)]
  have h2 := eq (D.t+2*D.r)
  rw [show D.t+2*D.r-D.r = D.t+D.r by omega,h1,add_sub_cancel_left] at h2
  have heq : F (D.t+2*D.r) + D.a + D.a * D.b (2*D.r) = 1 := by
    exact (show F (D.t+2*D.r) + D.a + D.a * D.b (2*D.r) = 0 ∨
        F (D.t+2*D.r) + D.a + D.a * D.b (2*D.r) = 1 from h2).resolve_left (by
      linarith only [D.ha,hnF (D.t+2*D.r),mul_nonneg D.ha.le (D.bn (2*D.r))])
  have hpeel : F (D.t+2*D.r) = D.b (D.t+2*D.r) := by
    apply D.spread_lt
    · intro y hy
      have h := later_strides hc y hy
      rw [hl,hr,Nat.cast_ofNat] at h
      omega
    · change F (D.t+2*D.r) < 1
      linarith only [heq,D.ha,mul_nonneg D.ha.le (D.bn (2*D.r))]
  rw [hpeel] at heq
  rcases hb with hb | hb
  · rw [hb,mul_zero] at heq
    exact ⟨hb,by linarith only [heq]⟩
  exfalso
  apply no _ (by omega) hb
  · rw [show D.t+(2*D.r-D.r) = D.t+D.r by omega]
    have h := S.next (D.t+D.r)
    rw [hsr,add_sub_cancel_right] at h
    have hx : D.b D.t ≤ S.w D.t := S.major _
    have hy : D.b (D.t+D.r) ≤ S.w (D.t+D.r) := S.major _
    linarith only [h,hx,hy,ht0,ht1]
  · rw [hb,mul_one] at heq
    linarith only [heq,ha]

theorem binary_cycle (d e f : Digit) (ds : List Digit)
    (hc : (d::e::f::ds).IsChain separated) (hr : d.stride = D.r)
    (hl : d.len = 2) (ha : D.a < 1/2)
    (hp : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
      ((d::e::f::ds).map Digit.poly).prod) :
    D.b (2*D.r) = 0 ∧ D.b (D.t+2*D.r) = 1-D.a :=
  D.binary_cycle_two d e (f::ds) hc hr hl ha hp

end One
end Letac
