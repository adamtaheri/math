module
public import Letac.Reach
public import Letac.Modular
public import Letac.GapAdvance
public import Letac.Far
public import Letac.Parity
import Letac.AP.Prefix
import Letac.MinGap
import Letac.Orient
public import Letac.Polynomial

/-! Divisibility obstructions from both endpoints and the exclusions
of three maximum-weight labels spaced by one or two. -/
public section
noncomputable section
namespace Letac
open Finset Polynomial

namespace Digit

private theorem row (d : Digit) (ds : List Digit) (n : ℕ) :
    (((d::ds).map poly).prod).coeff n = ∑ i ∈ range d.len,
      if i * d.stride.toNat ≤ n then
        ((ds.map poly).prod).coeff (n - i * d.stride.toNat) else 0 := by
  rw [List.map_cons, List.prod_cons, poly, sum_mul]
  change lcoeff ℤ n _ = _
  rw [map_sum]
  simp only [lcoeff_apply,coeff_X_pow_mul']

private theorem nn (ds : List Digit) (n : ℕ) : 0 ≤ ((ds.map poly).prod).coeff n := by
  induction ds generalizing n with
  | nil => simp [coeff_one]; split <;> omega
  | cons d ds ih =>
    rw [row]
    exact sum_nonneg fun i _ => by split <;> first | exact ih _ | exact le_rfl

private theorem stride_occurs (d : Digit) (ds : List Digit) :
    0 < (((d::ds).map poly).prod).coeff d.stride.toNat := by
  have h0 (es : List Digit) : 0 < ((es.map poly).prod).coeff 0 := by
    induction es with
    | nil => simp
    | cons e es ih =>
      rw [row]
      apply sum_pos' (fun i _ => by split <;> first | exact nn _ _ | exact le_rfl)
      exact ⟨0,mem_range.mpr (by have := e.hlen; omega),by simpa⟩
  rw [row]
  apply sum_pos' (fun i _ => by split <;> first | exact nn _ _ | exact le_rfl)
  exact ⟨1,mem_range.mpr d.hlen,by simpa using h0 ds⟩

private def occurs (ds : List Digit) (x : ℤ) : Prop :=
  0 ≤ x ∧ ((ds.map Digit.poly).prod).coeff x.toNat ≠ 0

variable {d e : Digit} {ds : List Digit} {x y : ℤ}

private theorem peel (hx : occurs (d::ds) x) :
    ∃ i : ℤ, 0 ≤ i ∧ i < d.len ∧ occurs ds (x-i*d.stride) := by
  obtain ⟨hx,hc⟩ := hx
  rw [row] at hc
  obtain ⟨i,hi,hne⟩ := exists_ne_zero_of_sum_ne_zero hc
  have hi' := mem_range.mp hi
  split at hne
  · rename_i h
    have hcast : ((i*d.stride.toNat : ℕ):ℤ) = (i:ℤ)*d.stride := by
      rw [Nat.cast_mul,Int.toNat_of_nonneg d.hstride.le]
    refine ⟨i,by omega,by omega,by omega,?_⟩
    rwa [show (x-(i:ℤ)*d.stride).toNat = x.toNat - i*d.stride.toNat by omega]
  · contradiction

private theorem digit_max {i : ℤ} (hi : i < d.len) :
    i*d.stride + d.stride ≤ d.len*d.stride := by
  have hh := mul_le_mul_of_nonneg_right (show i+1 ≤ (d.len:ℤ) by omega) d.hstride.le
  rwa [add_mul,one_mul] at hh

private theorem apart (h : (d::ds).IsChain separated) (hx : occurs (d::ds) x)
    (hy : occurs (d::ds) y) (hlt : x < y) : x + d.stride ≤ y := by
  induction ds generalizing d x y with
  | nil =>
    obtain ⟨i,_,_,_,hi⟩ := peel hx
    obtain ⟨j,_,_,_,hj⟩ := peel hy
    simp [coeff_one] at hi hj
    have hij : i < j := by
      by_contra! hh
      have := mul_le_mul_of_nonneg_right hh d.hstride.le
      omega
    have := mul_le_mul_of_nonneg_right (show i+1 ≤ j by omega) d.hstride.le
    rw [add_mul,one_mul] at this
    omega
  | cons e es ih =>
    obtain ⟨i,hi,hi',hi''⟩ := peel hx
    obtain ⟨j,hj,hj',hj''⟩ := peel hy
    obtain ⟨hs,hc⟩ := List.isChain_cons_cons.mp h
    have hip := mul_nonneg hi d.hstride.le
    have hjp := mul_nonneg hj d.hstride.le
    have him := digit_max hi'
    have hjm := digit_max hj'
    have hdr := d.hstride
    unfold separated at hs
    rcases lt_trichotomy (x-i*d.stride) (y-j*d.stride) with hlt'|he|hgt
    · have := ih hc hi'' hj'' hlt'; omega
    · have hij : i < j := by
        by_contra! hh
        have := mul_le_mul_of_nonneg_right hh d.hstride.le
        omega
      have := mul_le_mul_of_nonneg_right (show i+1 ≤ j by omega) d.hstride.le
      rw [add_mul,one_mul] at this
      omega
    · have := ih hc hj'' hi'' hgt; omega

private theorem consecutive (h : (d::e::ds).IsChain separated)
    {i j : ℤ} (_hi : 0 ≤ i) (hi' : i < d.len) (hj : 0 ≤ j)
    (hi'' : occurs (e::ds) (x-i*d.stride)) (hj'' : occurs (e::ds) (x+1-j*d.stride)) :
    i < j := by
  by_contra! hh
  have := mul_le_mul_of_nonneg_right hh d.hstride.le
  obtain ⟨hs,hc⟩ := List.isChain_cons_cons.mp h
  have hgap := apart hc hi'' hj'' (by omega)
  have hjp := mul_nonneg hj d.hstride.le
  have him := digit_max hi'
  have hdr := d.hstride
  unfold separated at hs
  omega

private theorem triple (h : (d::e::ds).IsChain separated)
    (hx : occurs (d::e::ds) x) (hy : occurs (d::e::ds) (x+1))
    (hz : occurs (d::e::ds) (x+2)) : d.stride = 1 ∧ 3 ≤ d.len := by
  have hgap := apart h hx hy (by omega)
  have hdr := d.hstride
  obtain ⟨i,hi,hi',hi''⟩ := peel hx
  obtain ⟨j,hj,hj',hj''⟩ := peel hy
  obtain ⟨k,hk,hk',hk''⟩ := peel hz
  have hij := consecutive h hi hi' hj hi'' hj''
  rw [show x+2=x+1+1 by omega] at hk''
  have hjk := consecutive h hj hj' hk hj'' hk''
  omega

private theorem outer (h : (d::ds).IsChain separated) :
    ∃ e ∈ d::ds, (∀ c ∈ d::ds, c.stride ≤ e.stride) ∧
      ∀ z : ℤ, occurs (d::ds) z → z + d.stride ≤ (e.len:ℤ)*e.stride := by
  induction ds generalizing d with
  | nil =>
    refine ⟨d,by simp,by simp,?_⟩
    intro z hz
    obtain ⟨i,_,hi',_,hi⟩ := peel hz
    simp [coeff_one] at hi
    have := digit_max hi'
    omega
  | cons e es ih =>
    obtain ⟨hs,hc⟩ := List.isChain_cons_cons.mp h
    obtain ⟨f,hf,hfe,hdeg⟩ := ih hc
    have hr := mul_le_mul_of_nonneg_right
      (show (1:ℤ) ≤ d.len by have := d.hlen; omega) d.hstride.le
    rw [one_mul] at hr
    unfold separated at hs
    refine ⟨f,List.mem_cons_of_mem _ hf,?_,?_⟩
    · intro c hm
      rcases List.mem_cons.mp hm with rfl|hc'
      · exact hr.trans (hs.le.trans (hfe _ (by simp)))
      · exact hfe _ hc'
    intro z hz
    obtain ⟨i,_,hi',hi''⟩ := peel hz
    have := digit_max hi'
    have := hdeg _ hi''
    omega

private theorem last_factor (h : (d::e::ds).IsChain separated)
    (hx : occurs (d::e::ds) x) :
    ∃ f ∈ d::e::ds, separated d f ∧ x + d.stride < (f.len:ℤ)*f.stride := by
  obtain ⟨hs,hc⟩ := List.isChain_cons_cons.mp h
  obtain ⟨f,hf,hfe,hdeg⟩ := outer hc
  obtain ⟨i,_,hi',hi''⟩ := peel hx
  have := digit_max hi'
  have := hdeg _ hi''
  have := d.hstride
  refine ⟨f,List.mem_cons_of_mem _ hf,hs.trans_le (hfe _ (by simp)),?_⟩
  unfold separated at hs
  omega

private theorem occurs_label {A : Die} (hp : A.indicator = (ds.map Digit.poly).prod)
    {x : ℤ} (hx : x ∈ A.maxima) : occurs ds (x-A.base) := by
  refine ⟨sub_nonneg.mpr (A.le_label (mem_filter.mp hx).1),?_⟩
  rw [← hp,Die.indicator]
  change lcoeff ℤ (x-A.base).toNat (∑ i ∈ A.maxima, (X : ℤ[X]) ^ (i-A.base).toNat) ≠ 0
  rw [map_sum]
  refine (sum_pos' (fun k _ => ?_) ⟨x,hx,?_⟩).ne'
  · simp only [lcoeff_apply,coeff_X_pow]
    split <;> omega
  · simp

private theorem step_two (h : (d::e::ds).IsChain separated)
    {i j : ℤ} (hi : 0 ≤ i) (hi' : i < d.len) (hj : 0 ≤ j) (hj' : j < d.len)
    (hi'' : occurs (e::ds) (x-i*d.stride)) (hj'' : occurs (e::ds) (x+2-j*d.stride))
    (hlen : d.len = 2) :
    (d.stride = 1 ∧ i = 1 ∧ j = 0) ∨ (d.stride = 2 ∧ i = 0 ∧ j = 1) := by
  obtain ⟨hs,hc⟩ := List.isChain_cons_cons.mp h
  have hdr := d.hstride
  unfold separated at hs
  rw [hlen] at hs
  push_cast at hs
  have ha : x-i*d.stride = x+2-j*d.stride ∨
      x-i*d.stride + e.stride ≤ x+2-j*d.stride ∨
      x+2-j*d.stride + e.stride ≤ x-i*d.stride := by
    rcases lt_trichotomy (x-i*d.stride) (x+2-j*d.stride) with ht|he|ht
    · exact Or.inr (Or.inl (apart hc hi'' hj'' ht))
    · exact Or.inl he
    · exact Or.inr (Or.inr (apart hc hj'' hi'' ht))
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;>
    simp only [zero_mul,one_mul] at ha <;> omega

private theorem triple_two (h : (d::e::ds).IsChain separated)
    (hx : occurs (d::e::ds) x) (hy : occurs (d::e::ds) (x+2))
    (hz : occurs (d::e::ds) (x+4)) : d.stride ≤ 2 ∧ 3 ≤ d.len := by
  have hgap := apart h hx hy (by omega)
  refine ⟨by omega, ?_⟩
  by_contra! hsmall
  have hlen : d.len = 2 := by have := d.hlen; omega
  obtain ⟨i,hi,hi',hi''⟩ := peel hx
  obtain ⟨j,hj,hj',hj''⟩ := peel hy
  obtain ⟨k,hk,hk',hk''⟩ := peel hz
  have hij := step_two h hi hi' hj hj' hi'' hj'' hlen
  rw [show x+4=x+2+2 by omega] at hk''
  have hjk := step_two h hj hj' hk hk' hj'' hk'' hlen
  omega

/-- A triple with step two forces at least three positions in each first
progression. The first stride is either one or two. -/
theorem step_two_shape {A : Die} (hp : A.indicator = ((d::e::ds).map Digit.poly).prod)
    (hc : (d::e::ds).IsChain separated)
    (hx : x ∈ A.maxima) (hy : x+2 ∈ A.maxima) (hz : x+4 ∈ A.maxima) :
    (d.stride = 1 ∨ d.stride = 2) ∧ 3 ≤ d.len := by
  have hx' := occurs_label hp hx
  have hy' := occurs_label hp hy
  have hz' := occurs_label hp hz
  rw [show x+2-A.base = x-A.base+2 by omega] at hy'
  rw [show x+4-A.base = x-A.base+4 by omega] at hz'
  obtain ⟨h2,h3⟩ := triple_two hc hx' hy' hz'
  exact ⟨by have := d.hstride; omega, h3⟩

end Digit

private theorem Weak.nearer (W : Weak) :
    ∃ E : Weak, E.u = W.u ∧ E.p = W.p ∧ E.t = min W.t (W.u W.p-W.t) := by
  rcases le_total W.t (W.u W.p-W.t) with h | h
  · exact ⟨W,rfl,rfl,(min_eq_left h).symm⟩
  obtain ⟨E,hu,hp,ht,-⟩ := W.reverse_exists
  exact ⟨E,hu,hp,ht.trans (min_eq_right h).symm⟩

variable {A B : Die}

private theorem Flat.nearer_model (h : Flat A B) (hl : A.oneLight)
    {i : ℤ} (hi : i ∈ A.s) (hn : i ∉ A.maxima) :
    ∃ W : Weak, W.u W.p = A.last-A.base ∧ W.t = min (i-A.base) (A.last-i) ∧
      2*W.t ≤ W.u W.p ∧ A.maxima = (range (W.p+1)).image (fun j => A.base + W.u j) := by
  unfold Die.oneLight at hl
  rw [h.maxima_eq] at hl hn ⊢
  have hx (k : ℤ) : (k ∈ A.s ∧ k ∉ A.units) ↔ (k ∈ A.s ∧ A.x k < 1) := by
    refine and_congr_right fun hk => ?_
    rw [Die.mem_units, and_iff_right hk]
    exact (h.normalize.left_le hk).lt_iff_ne.symm
  simp_rw [hx] at hl
  obtain ⟨W,-,-,hu,ht⟩ := h.exists_weak_of_unique hl
  have ht' := ht _ hi ((hx i).mp ⟨hi,hn⟩).2
  have hlast : W.u W.p = A.last-A.base := by
    have hm : A.last ∈ A.units := Die.mem_units.mpr ⟨A.last_mem,h.normalize.last_left⟩
    have he : A.base + W.u W.p ∈ A.units := by
      rw [hu]; exact mem_image_of_mem _ (by simp)
    have hle := A.label_le (Die.mem_units.mp he).1
    rw [hu] at hm
    obtain ⟨k,hk,heq⟩ := mem_image.mp hm
    rcases (Nat.le_of_lt_succ (mem_range.mp hk)).eq_or_lt with he|he
    · rw [he] at heq; omega
    · have := W.inc he le_rfl; omega
  obtain ⟨E,hU,hP,hT⟩ := W.nearer
  exact ⟨E,by rw [hU,hP,hlast],by omega,by rw [hU,hP]; omega,by rw [hu,hP,hU]⟩

private theorem Weak.to_near_one (W : Weak) (h : W.u 1 < W.t) :
    ∃ D : One, D.u = W.u ∧ D.p = W.p ∧ D.t = W.t := by
  have hw := W.hp
  have h1 : 0 < W.u 1 := by
    simpa [W.u0] using W.inc (by decide : 0 < 1) (by omega)
  let D : One := { p := W.p, hp := by omega
                   u := W.u, r := W.u 1, t := W.t, a := W.a, b := W.b
                   u0 := W.u0, u1 := rfl, hr := h1, step := W.minimum, symm := W.symm
                   ht := h
                   lt_end := W.lt_end, off := W.off, ha := W.ha, small := W.small
                   b0 := W.b0, bn := W.bn, bound := W.bound, neg := W.neg
                   finite := W.finite, flat := W.flat }
  exact ⟨D,rfl,rfl,rfl⟩

private theorem Weak.first_le_stride (W : Weak) (d : Digit) (ds : List Digit)
    (hp : (∑ k ∈ range (W.p+1), (X : ℤ[X]) ^ (W.u k).toNat) =
      ((d::ds).map Digit.poly).prod) : W.u 1 ≤ d.stride := by
  by_contra! ht
  have hz := Digit.stride_occurs d ds
  rw [← hp] at hz
  change 0 < lcoeff ℤ d.stride.toNat (∑ k ∈ range (W.p+1), (X : ℤ[X]) ^ (W.u k).toNat) at hz
  rw [map_sum] at hz
  apply hz.ne'
  refine sum_eq_zero fun k hk => ?_
  rw [lcoeff_apply,coeff_X_pow]
  have hd := d.hstride
  rcases Nat.eq_zero_or_pos k with he|he
  · rw [he,W.u0,ite_eq_right (by omega)]
  · have hk' : W.u 1 ≤ W.u k := by
      rcases (show 1 ≤ k from he).eq_or_lt with h|h
      · rw [h]
      exact (W.inc h (Nat.le_of_lt_succ (mem_range.mp hk))).le
    rw [ite_eq_right (by omega)]

private theorem Weak.two_lt_light (W : Weak) (hr : W.u 1 = 2) : W.u 1 < W.t := by
  by_contra! h
  have he := W.off 1 (by have := W.hp; omega)
  have ht : W.t = 1 := by have := W.ht; omega
  have h0 := (AP.origin W.toRaw (AP.pos1 W.toRaw) (by decide)).2
  have h1 := (AP.first W.toRaw).1
  change W.b (W.u 1-W.t) = 0 at h0
  change W.b W.t = 1-W.a at h1
  rw [show W.u 1 - W.t = W.t by omega,h1] at h0
  linarith [W.small]

private theorem Weak.indicator (W : Weak)
    (hu : A.maxima = (range (W.p+1)).image (fun j => A.base + W.u j)) :
    (∑ k ∈ range (W.p+1), (X : ℤ[X]) ^ (W.u k).toNat) = A.indicator := by
  have hinj : Set.InjOn (fun k => A.base + W.u k) ↑(range (W.p+1)) := by
    intro k hk l hl' heq'
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    have hl'' := Nat.le_of_lt_succ (mem_range.mp hl')
    dsimp at heq'
    rcases lt_trichotomy k l with hkl|hkl|hkl
    · have := W.inc hkl hl''; omega
    · exact hkl
    · have := W.inc hkl hk'; omega
  rw [Die.indicator,hu,sum_image hinj]
  simp only [add_sub_cancel_left]

theorem Flat.stride_not_dvd (h : Flat A B) (hl : A.oneLight)
    {ds : List Digit} (hp : A.indicator = (ds.map Digit.poly).prod)
    {d e : Digit} (hd : d ∈ ds) (he : e ∈ ds) (hs : separated d e)
    (hlen : 3 ≤ d.len) (hm : A.last-A.base < (e.len:ℤ)*e.stride)
    {i : ℤ} (hi : i ∈ A.s) (hn : i ∉ A.maxima) :
    ¬ d.stride ∣ min (i-A.base) (A.last-i) := by
  obtain ⟨W,hw,ht,hor,hu⟩ := h.nearer_model hl hi hn
  obtain ⟨es,heq⟩ := split_digits hd he hs
  have hpoly : (∑ k ∈ range (W.p+1), (X : ℤ[X]) ^ (W.u k).toNat) =
      e.poly * (d.poly * (es.map Digit.poly).prod) := by
    exact ((W.indicator hu).trans hp).trans heq
  rw [← ht]
  intro hdvd
  have hlo := W.first_le_stride d (e::es) (by
    simp only [List.map_cons,List.prod_cons]
    rw [hpoly,mul_left_comm])
  have hh := Int.le_of_dvd W.ht hdvd
  have hne := W.off 1 (by have := W.hp; omega)
  obtain ⟨D,hd',hp',ht'⟩ := W.to_near_one (by omega)
  apply D.stride_not_dvd d e es hs hlen (by rw [hd',hp',hw]; exact hm)
    (by rw [hd',hp',ht']; exact hor) (by rw [hd',hp']; exact hpoly)
  rwa [ht']

/-- The orientation with the farther distance needs an extra check at
the wrap of the upper window. The successive excesses force the
offending coefficient to vanish. -/
theorem Flat.farther_stride (h : Flat A B) (hl : A.oneLight)
    {ds : List Digit} (hp : A.indicator = (ds.map Digit.poly).prod) (hc : ds.IsChain separated)
    {d e : Digit} (hd : d ∈ ds) (he : e ∈ ds) (hs : separated d e)
    (hlen : 3 ≤ d.len) (hm : A.last-A.base < (e.len:ℤ)*e.stride)
    {i : ℤ} (hi : i ∈ A.s) (hn : i ∉ A.maxima) :
    ¬ d.stride ∣ max (i-A.base) (A.last-i) := by
  obtain ⟨W,hw,ht,hor,hu⟩ := h.nearer_model hl hi hn
  obtain ⟨E,hE,hpE,htE,-⟩ := W.reverse_exists
  obtain ⟨D,hD,hpD,htD⟩ := E.to_near_one (by
    have h1 := W.minimum 1 (by have := W.hp; omega)
    change W.u 1 + W.u 1 ≤ W.u 2 at h1
    have h2 : W.u 2 ≤ W.u W.p := by
      rcases W.hp.eq_or_lt with h|h
      · rw [h]
      exact (W.inc h le_rfl).le
    have hne := E.off 1 (by have := E.hp; omega)
    rw [hE,htE] at hne ⊢
    omega)
  have hm' : D.u D.p < (e.len:ℤ)*e.stride := by rwa [hD,hpD,hE,hpE,hw]
  have hor' : D.u D.p ≤ 2*D.t := by rw [hD,hpD,hE,hpE,htD,htE]; omega
  have ht' : D.t = max (i-A.base) (A.last-i) := by rw [htD,htE,hw,ht]; omega
  have hpoly : (∑ k ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u k).toNat) =
      (ds.map Digit.poly).prod := by
    rw [hD,hpD,hE,hpE]
    exact (W.indicator hu).trans hp
  obtain ⟨es,heq⟩ := split_digits hd he hs
  have hz := D.gap_advance_inner d e ds hor' hpoly hc hd he hm' hs
  rw [← ht']
  exact D.far_stride d e es hs hlen (D.lt_end.trans hm') hz.1 (hpoly.trans heq)

theorem Flat.no_three_consecutive (h : Flat A B) (hl : A.oneLight) {x : ℤ}
    (hx : x ∈ A.maxima) (hy : x+1 ∈ A.maxima) (hz : x+2 ∈ A.maxima) : False := by
  obtain ⟨ds,⟨hlen,hc,-,hp⟩,-⟩ := h.factor_maxima hl
  match ds with
  | [] => simp at hlen
  | [_] => simp at hlen
  | d::e::ds =>
    have hx' := Digit.occurs_label hp hx
    have hy' := Digit.occurs_label hp hy
    have hz' := Digit.occurs_label hp hz
    rw [show x+1-A.base = x-A.base+1 by omega] at hy'
    rw [show x+2-A.base = x-A.base+2 by omega] at hz'
    obtain ⟨h1,h3⟩ := Digit.triple hc hx' hy' hz'
    have he : A.last ∈ A.maxima := by
      rw [h.maxima_eq]
      exact Die.mem_units.mpr ⟨A.last_mem,h.normalize.last_left⟩
    obtain ⟨f,hf',hs,hm⟩ := Digit.last_factor hc (Digit.occurs_label hp he)
    obtain ⟨i,hi,hn⟩ := hl.exists
    have := d.hstride
    have hv := Flat.stride_not_dvd h hl hp (d := d) (by simp) hf' hs h3 (by omega) hi hn
    exact hv (by rw [h1]; exact one_dvd _)

open Companion in
/-- Three consecutive unit coefficients obstruct every one-light
polynomial, for any nonnegative nonzero partner. -/
theorem three_consecutive_obstruction (U : Finset ℕ)
    {x : ℕ} (hx : x ∈ U) (hy : x+1 ∈ U) (hz : x+2 ∈ U)
    (t : ℕ) (ht : t ∉ U) (a : ℝ) (ha : 0 < a) (hs : a < 1)
    (M : ℝ[X]) (hm : M ≠ 0) (hpos : ∀ n, 0 ≤ M.coeff n) :
    ∃ n : ℕ, (((∑ i ∈ U, X^i) + C a*X^t)*M).coeff n ∉ ({0,1} : Set ℝ) := by
  by_contra! h
  have hf := flat_of_binary M hm hpos U t a ha ht h
  have hl := (light U t a ha hs ht ⟨x,hx⟩).1
  have he := maxima U t a ha hs ht ⟨x,hx⟩
  refine Flat.no_three_consecutive hf hl (x := x) ?_ ?_ ?_
  · rw [he]; exact mem_image_of_mem _ hx
  · rw [he]; exact mem_image.mpr ⟨x+1,hy,by simp⟩
  · rw [he]; exact mem_image.mpr ⟨x+2,hz,by simp⟩

namespace FinitePMF
variable {P Q : FinitePMF} {joint : ℤ → ℤ → ℝ}

/-- A digit of length at least three below the last one cannot divide the
lighter label's distance to the nearer endpoint. -/
theorem Independent.stride_not_dvd (h : Independent P Q joint)
    (hu : UniformOn (attainable P Q) (sumProb P Q joint))
    (hl : P.toDie.oneLight) {ds : List Digit}
    (hp : P.toDie.indicator = (ds.map Digit.poly).prod)
    {d e : Digit} (hd : d ∈ ds) (he : e ∈ ds) (hs : separated d e)
    (hlen : 3 ≤ d.len) (hm : P.toDie.last-P.toDie.base < (e.len:ℤ)*e.stride)
    {i : ℤ} (hi : i ∈ P.toDie.s) (hn : i ∉ P.toDie.maxima) :
    ¬ d.stride ∣ min (i-P.toDie.base) (P.toDie.last-i) :=
  Flat.stride_not_dvd (h.uniformSum_iff_flat.mp hu) hl hp hd he hs hlen hm hi hn

/-- For the separated factorization the largest stride always supplies
the required upper factor. -/
theorem Independent.inner_stride (h : Independent P Q joint)
    (hu : UniformOn (attainable P Q) (sumProb P Q joint))
    (hl : P.toDie.oneLight) {ds : List Digit}
    (hp : P.toDie.indicator = (ds.map Digit.poly).prod) (hc : ds.IsChain separated)
    {d e : Digit} (hd : d ∈ ds) (he : e ∈ ds) (hs : separated d e) (hlen : 3 ≤ d.len)
    {i : ℤ} (hi : i ∈ P.toDie.s) (hn : i ∉ P.toDie.maxima) :
    ¬ d.stride ∣ min (i-P.toDie.base) (P.toDie.last-i) := by
  cases ds with
  | nil => simp at hd
  | cons c cs =>
    have hf := h.uniformSum_iff_flat.mp hu
    have htop : P.toDie.last ∈ P.toDie.maxima := by
      rw [hf.maxima_eq]
      exact Die.mem_units.mpr ⟨P.toDie.last_mem,hf.normalize.last_left⟩
    obtain ⟨f,hf',hmax,hbound⟩ := Digit.outer hc
    have ht := hbound _ (Digit.occurs_label hp htop)
    have := c.hstride
    exact Independent.stride_not_dvd h hu hl hp hd hf' (hs.trans_le (hmax e he)) hlen
      (by omega) hi hn

/-- Neither distance of the lighter label to an endpoint can be
a multiple of a nonfinal stride of length at least three. -/
theorem Independent.both_endpoints (h : Independent P Q joint)
    (hu : UniformOn (attainable P Q) (sumProb P Q joint))
    (hl : P.toDie.oneLight) {ds : List Digit}
    (hp : P.toDie.indicator = (ds.map Digit.poly).prod) (hc : ds.IsChain separated)
    {d e : Digit} (hd : d ∈ ds) (he : e ∈ ds) (hs : separated d e) (hlen : 3 ≤ d.len)
    {i : ℤ} (hi : i ∈ P.toDie.s) (hn : i ∉ P.toDie.maxima) :
    (¬ d.stride ∣ i-P.toDie.base) ∧ (¬ d.stride ∣ P.toDie.last-i) := by
  have hn' := h.inner_stride hu hl hp hc hd he hs hlen hi hn
  have hf := h.uniformSum_iff_flat.mp hu
  have hf' : ¬ d.stride ∣ max (i-P.toDie.base) (P.toDie.last-i) := by
    cases ds with
    | nil => simp at hd
    | cons c cs =>
      have htop : P.toDie.last ∈ P.toDie.maxima := by
        rw [hf.maxima_eq]
        exact Die.mem_units.mpr ⟨P.toDie.last_mem,hf.normalize.last_left⟩
      obtain ⟨f,hf'',hmax,hbound⟩ := Digit.outer hc
      have ht := hbound _ (Digit.occurs_label hp htop)
      have := c.hstride
      exact Flat.farther_stride hf hl hp hc hd hf'' (hs.trans_le (hmax e he)) hlen
        (by omega) hi hn
  rcases le_total (i-P.toDie.base) (P.toDie.last-i) with h|h
  · rw [min_eq_left h] at hn'
    rw [max_eq_right h] at hf'
    exact ⟨hn',hf'⟩
  · rw [min_eq_right h] at hn'
    rw [max_eq_left h] at hf'
    exact ⟨hf',hn'⟩

/-- A one-light die giving a uniform sum cannot have three consecutive
integer labels of maximum probability. -/
theorem Independent.no_three_consecutive (h : Independent P Q joint)
    (hu : UniformOn (attainable P Q) (sumProb P Q joint))
    (hl : P.toDie.oneLight) {x : ℤ} (hx : x ∈ P.toDie.maxima)
    (hy : x+1 ∈ P.toDie.maxima) (hz : x+2 ∈ P.toDie.maxima) : False := by
  exact Flat.no_three_consecutive (h.uniformSum_iff_flat.mp hu) hl hx hy hz

end FinitePMF

/-- A triple of maximum-weight labels spaced by two rules out exactly
one lighter label. -/
theorem Flat.no_step_two (h : Flat A B) (hl : A.oneLight) {x : ℤ}
    (hx : x ∈ A.maxima) (hy : x+2 ∈ A.maxima) (hz : x+4 ∈ A.maxima) : False := by
  obtain ⟨ds,⟨hlen,hc,-,hp⟩,-⟩ := h.factor_maxima hl
  match ds with
  | [] => simp at hlen
  | [_] => simp at hlen
  | d::e::ds =>
    obtain ⟨hstride,h3⟩ := Digit.step_two_shape hp hc hx hy hz
    have he : A.last ∈ A.maxima := by
      rw [h.maxima_eq]
      exact Die.mem_units.mpr ⟨A.last_mem,h.normalize.last_left⟩
    obtain ⟨f,hf,hs,hm⟩ := Digit.last_factor hc (Digit.occurs_label hp he)
    obtain ⟨i,hi,hn⟩ := hl.exists
    have hd : d ∈ d::e::ds := by simp
    rcases hstride with h1|h2
    · have hv := Flat.stride_not_dvd h hl hp hd hf hs h3 (by omega) hi hn
      exact hv (by rw [h1]; exact one_dvd _)
    obtain ⟨W,hw,-,hor,hu⟩ := h.nearer_model hl hi hn
    have hpoly := (W.indicator hu).trans hp
    have hr : W.u 1 = 2 := by
      have hle := W.first_le_stride d (e::ds) hpoly
      have hpos : W.u 0 < W.u 1 := W.inc (by decide) (by have := W.hp; omega)
      have hmem (k : ℕ) (hk : k ≤ W.p) : Digit.occurs (d::e::ds) (W.u k) := by
        have hm' : A.base + W.u k ∈ A.maxima := by
          rw [hu]
          exact mem_image_of_mem _ (mem_range.mpr (by omega))
        simpa only [add_sub_cancel_left] using Digit.occurs_label hp hm'
      have := Digit.apart hc (hmem 0 (Nat.zero_le _)) (hmem 1 (by have := W.hp; omega)) hpos
      rw [W.u0] at this
      omega
    obtain ⟨D,hu',hp',ht'⟩ := W.to_near_one (W.two_lt_light hr)
    obtain ⟨es,hfac⟩ := split_digits hd hf hs
    exact One.parity D d f es hs h3 h2 (by rw [← D.u1,hu',hr]) (by omega)
      (by rw [hu',hp']; exact hpoly.trans hfac)

open Companion in
/-- A step-two triple of unit coefficients obstructs a nonnegative
nonzero multiplier for every placement and weight of a single lighter term. -/
theorem step_two_obstruction (U : Finset ℕ)
    {x : ℕ} (hx : x ∈ U) (hy : x+2 ∈ U) (hz : x+4 ∈ U)
    (t : ℕ) (ht : t ∉ U) (a : ℝ) (ha : 0 < a) (hs : a < 1)
    (M : ℝ[X]) (hm : M ≠ 0) (hpos : ∀ n, 0 ≤ M.coeff n) :
    ∃ n : ℕ, (((∑ i ∈ U, X^i) + C a*X^t)*M).coeff n ∉ ({0,1} : Set ℝ) := by
  by_contra! h
  have hf := flat_of_binary M hm hpos U t a ha ht h
  have hl := (light U t a ha hs ht ⟨x,hx⟩).1
  have he := maxima U t a ha hs ht ⟨x,hx⟩
  refine Flat.no_step_two hf hl (x := x) ?_ ?_ ?_
  · rw [he]; exact mem_image_of_mem _ hx
  · rw [he]; exact mem_image.mpr ⟨x+2,hy,by simp⟩
  · rw [he]; exact mem_image.mpr ⟨x+4,hz,by simp⟩

namespace FinitePMF

/-- Independent finite laws with uniform attainable sums cannot have
three maxima spaced by two on a die with exactly one lighter label. -/
theorem Independent.no_step_two {P Q : FinitePMF} {joint : ℤ → ℤ → ℝ}
    (h : Independent P Q joint)
    (hu : UniformOn (attainable P Q) (sumProb P Q joint))
    (hl : P.toDie.oneLight) {x : ℤ} (hx : x ∈ P.toDie.maxima)
    (hy : x+2 ∈ P.toDie.maxima) (hz : x+4 ∈ P.toDie.maxima) : False := by
  exact Flat.no_step_two (h.uniformSum_iff_flat.mp hu) hl hx hy hz

end FinitePMF

end Letac
