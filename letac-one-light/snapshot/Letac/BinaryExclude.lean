module
public import Letac.BinaryWeak
public import Letac.FirstRoom
import Letac.BinaryShort
import Letac.BinaryCycle
import Letac.BinarySecond
import Letac.BinarySquare
import Letac.FirstCycle
import Letac.MinGap
import Letac.Orient
import Letac.AP.Prefix

/-! The binary first progression cannot occur. The light label is
oriented towards the nearer endpoint, then the two possible orders
of the first stride and the light position are handled separately. -/
public section
noncomputable section
namespace Letac
open Finset Polynomial Digit

namespace BinaryEnd

private theorem append_last (e : Digit) (ds : List Digit) :
    ∃ l : List Digit, ∃ v : Digit, e::ds = l++[v] := by
  induction ds generalizing e with
  | nil => exact ⟨[],e,rfl⟩
  | cons d ds ih =>
    obtain ⟨l,v,h⟩ := ih d
    exact ⟨e::l,v,by simp [h]⟩

private theorem gap {d v : Digit} {l : List Digit} (hc : (d::(l++[v])).IsChain separated) :
    (d.len:ℤ)*d.stride + span l < v.stride := by
  induction l generalizing d with
  | nil =>
    simpa [span,separated] using (List.isChain_cons_cons.mp hc).1
  | cons u l ih =>
    obtain ⟨hs,hu⟩ := List.isChain_cons_cons.mp hc
    unfold separated at hs
    have := ih hu
    rw [span]
    omega

private theorem span_mem {l : List Digit} {u : Digit} (hu : u ∈ l) : u.stride ≤ span l := by
  induction l with
  | nil => simp at hu
  | cons d l ih =>
    rw [span]
    have := d.wid
    have := d.hstride
    rcases List.mem_cons.mp hu with rfl|hu
    · have := span_nonneg l; omega
    · have := ih hu; omega

private theorem span_last (l : List Digit) (v : Digit) :
    span (l++[v]) = span l + ((v.len:ℤ)*v.stride-v.stride) := by
  induction l with
  | nil => simp [span]
  | cons d l ih => simp [span,ih,add_assoc]

private theorem front {d v : Digit} {l : List Digit} (hc : (d::(l++[v])).IsChain separated)
    (hl : d.len=2) : ∀ u ∈ l, 2*d.stride < u.stride := by
  intro u hu
  simpa [hl] using One.later_strides hc u (List.mem_append_left _ hu)

private theorem commute (d v : Digit) (l : List Digit) :
    ((d::(l++[v])).map Digit.poly).prod = v.poly * (d.poly * (l.map Digit.poly).prod) := by
  simp only [List.map_append,List.prod_append,List.map_cons,List.prod_cons,
    List.map_nil,List.prod_nil,mul_one]
  ac_rfl

private theorem long (D : One) {d v : Digit} {l : List Digit}
    (hc : (d::(l++[v])).IsChain separated) (hl : d.len = 2) (hr : d.stride = D.r)
    (hor : 2*D.t < D.u D.p) (ha : D.a < 1/2) (hb : D.b (D.t+2*D.r) = 1-D.a)
    (hp : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
      ((d::(l++[v])).map Digit.poly).prod) : False := by
  have hgap := gap hc
  rw [hl,Nat.cast_ofNat,hr] at hgap
  have hm := D.length_eq _ hp
  rw [span,hl,Nat.cast_ofNat,hr,span_last] at hm
  have hnn := span_nonneg l
  have hv := v.wid
  have ht := D.ht
  have hrp := D.hr
  have hs : separated d v := by unfold separated; rw [hl,Nat.cast_ofNat,hr]; omega
  have hw := hp.trans (commute d v l)
  have hmid (u : Digit) (hu : u ∈ l) :
      2*D.r < u.stride ∧ u.stride < v.stride ∧
      D.t+2*D.r+u.stride < (v.len:ℤ)*v.stride := by
    have := span_mem hu
    have := front hc hl u hu
    omega
  obtain ⟨h0,h1,h2,hz,hzm⟩ := D.binary_second d v l hr hl (by omega) (by omega) hmid ha hb hw
  have hb0 : 0 < D.b (2*D.t) := by linarith only [h0,ha,sq_nonneg D.a]
  have hb1 : 0 < D.b (2*D.t+D.r) := by
    nlinarith only [h1,mul_lt_mul_of_pos_left ha D.ha]
  obtain ⟨hw2,hw3,hw4⟩ := D.binary_square_wrap_all hc (e:=v) (by simp) hr hor
    (by omega) hp hb0 hb1
  have hh := hr.le.trans ht.le
  have he := D.extracted d v l hs hh hw
  let S : Strip := ⟨D,d,v,hs,hh,One.spread l D.b,he.1,he.2.1,he.2.2⟩
  rw [← hr] at h1 h2 hz hzm hb hw2 hw3 hw4
  exact S.binary_square_all hl hr (show 2*d.stride < v.stride by omega)
    (show 2*D.t+d.stride < (v.len:ℤ)*v.stride by omega) hw4 ha h0 h1 h2 hz hzm hb hw2 hw3

private theorem spread_base (W : Weak) {l : List Digit} {n : ℤ}
    (hh : ∀ u ∈ l, n < u.stride) : One.spread l W.b n = W.b n := by
  induction l generalizing n with
  | nil => rw [One.spread_nil]
  | cons d l ih =>
    rw [One.spread_cons,block,sum_eq_single_of_mem 0 (mem_range.mpr (by have := d.hlen; omega))]
    · simpa using ih (fun u hu => hh u (List.mem_cons_of_mem _ hu))
    intro k _ hk
    have ht := hh d (by simp)
    have := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ k by omega) d.hstride.le
    rw [ih (fun u _ => by have := u.hstride; omega)]
    exact W.neg _ (by omega)

/-- Use the second stride as the outer one for this comparison.
Every remaining stride is then beyond all required second-layer entries. -/
private theorem short (W : Weak) {d e : Digit} {ds : List Digit}
    (hc : (d::e::ds).IsChain separated) (hl : d.len = 2)
    (ht : W.t < d.stride) (ha : W.a < 1/2) (hn : W.a * 3 ≠ 1)
    (hp : (∑ i ∈ range (W.p+1), (X : ℤ[X]) ^ (W.u i).toNat) =
      ((d::e::ds).map Digit.poly).prod) : False := by
  obtain ⟨hs,hchain⟩ := List.isChain_cons_cons.mp hc
  have hv : 2*d.stride < e.stride := by simpa [separated,hl] using hs
  have same (n : ℤ) (h : n ≤ 4*d.stride) : One.spread ds W.b n = W.b n := by
    apply spread_base
    intro u hu
    have := One.later_strides hchain u hu
    have := e.wid
    omega
  have hh := d.hstride
  have flat (n : ℤ) :
      block e.stride e.len (fun z => One.spread ds W.b z + One.spread ds W.b (z-d.stride)) n +
        W.a*W.b (n-W.t) ∈ ({0,1} : Set ℝ) := by
    obtain ⟨D,hu,hp',-⟩ := W.oriented
    have eq : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
        ((e::d::ds).map Digit.poly).prod := by
      rw [hu,hp',hp]
      simp only [List.map_cons,List.prod_cons,mul_left_comm]
    have hsp := D.spread_eq _ eq W.b n
    rw [hu,hp',One.spread_cons] at hsp
    have he : One.spread (d::ds) W.b =
        fun z => One.spread ds W.b z + One.spread ds W.b (z-d.stride) := by
      funext z
      simp [One.spread_cons,block,hl,sum_range_succ]
    rw [he] at hsp
    rw [hsp]
    exact W.flat n
  let S : Short := {
    r := d.stride, t := W.t, v := e.stride, Q := e.len
    a := W.a, b := W.b, G := One.spread ds W.b
    ht := W.ht, hr := ht, hv := hv, hQ := e.hlen, ha := W.ha, half := ha, third := hn
    bn := W.bn, neg := W.neg, b0 := W.b0
    early := fun _ h => AP.early W.toRaw h
    major := One.spread_le _ W.bn
    same := fun n h => same n (by omega)
    peel := fun n h _ => same n (by omega)
    flat := flat }
  exact S.contra (fun _ _ => same (2*W.t+2*d.stride) (by omega))

end BinaryEnd

/-- Orient the single light towards the nearer endpoint. For the first
gap, use the first two digits. Further in, use the first and last digits.
Both cases give the upper-window square obstruction. -/
theorem Weak.binary_exclude (W : Weak) {d e : Digit} {ds : List Digit}
    (hc : (d::e::ds).IsChain separated) (hl : d.len = 2) (hr : W.u 1 = d.stride)
    (hor : 2*W.t < W.u W.p) (ha : W.a < 1/2) (hn : W.a * 3 ≠ 1)
    (hp : (∑ i ∈ range (W.p+1), (X : ℤ[X]) ^ (W.u i).toNat) =
      ((d::e::ds).map Digit.poly).prod) : False := by
  rcases lt_or_ge W.t d.stride with ht|ht
  · exact BinaryEnd.short W hc hl ht ha hn hp
  have hw := W.hp
  have h1 := W.off 1 (by omega)
  let D : One := {
    p := W.p, hp := by omega, u := W.u, r := W.u 1, t := W.t, a := W.a, b := W.b
    u0 := W.u0, u1 := rfl, hr := by rw [hr]; exact d.hstride
    step := W.minimum, symm := W.symm, ht := by omega
    lt_end := W.lt_end, off := W.off, ha := W.ha, small := W.small
    b0 := W.b0, bn := W.bn, bound := W.bound, neg := W.neg
    finite := W.finite, flat := W.flat }
  have hb := (D.binary_cycle_two d e ds hc hr.symm hl ha hp).2
  obtain ⟨l,v,he⟩ := BinaryEnd.append_last e ds
  rw [he] at hc hp
  exact BinaryEnd.long D hc hl hr.symm hor ha hb hp

end Letac
