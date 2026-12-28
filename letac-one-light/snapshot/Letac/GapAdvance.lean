module
public import Letac.Reach
import Letac.Translated
import Mathlib.Algebra.Polynomial.Coeff

/-! Following the successive digit excesses across the last gap. -/
public section
noncomputable section
namespace Letac
open Finset Polynomial

namespace Digit

@[expose] def span : List Digit → ℤ
  | [] => 0
  | d::ds => (d.len:ℤ)*d.stride-d.stride + span ds

theorem wid (d : Digit) : 2*d.stride ≤ (d.len:ℤ)*d.stride :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast d.hlen) d.hstride.le

theorem span_nonneg (ds : List Digit) : 0 ≤ span ds := by
  induction ds with
  | nil => exact le_rfl
  | cons d ds ih =>
    rw [span]
    have := d.wid
    have := d.hstride
    omega

private theorem coeffs (d : Digit) (ds : List Digit) (n : ℕ) :
    (((d::ds).map poly).prod).coeff n = ∑ i ∈ range d.len,
      if i * d.stride.toNat ≤ n then
        ((ds.map poly).prod).coeff (n - i * d.stride.toNat) else 0 := by
  rw [List.map_cons, List.prod_cons,poly,sum_mul]
  change lcoeff ℤ n _ = _
  rw [map_sum]
  simp only [lcoeff_apply,coeff_X_pow_mul']

private theorem ends (ds : List Digit) :
    (((ds.map poly).prod).coeff (span ds).toNat = 1) ∧
    ∀ n : ℕ, span ds < n → ((ds.map poly).prod).coeff n = 0 := by
  induction ds with
  | nil =>
    simp [span,coeff_one]
    intros
    omega
  | cons d ds ih =>
    have hl := d.hlen
    have hs := d.hstride
    have hn := span_nonneg ds
    have hcast (i : ℕ) : ((i*d.stride.toNat : ℕ) : ℤ) = (i:ℤ)*d.stride := by
      rw [Nat.cast_mul,Int.toNat_of_nonneg hs.le]
    have hi := hcast (d.len-1)
    rw [Nat.cast_sub (by omega),Nat.cast_one,sub_mul,one_mul] at hi
    rw [span,coeffs,sum_eq_single_of_mem (d.len-1) (mem_range.mpr (by omega))]
    · rw [ite_eq_left (by omega), show
        ((d.len:ℤ)*d.stride-d.stride+span ds).toNat-(d.len-1)*d.stride.toNat = (span ds).toNat
          by omega,ih.1]
      refine ⟨rfl,?_⟩
      intro n h
      rw [coeffs]
      refine sum_eq_zero fun i hi' => ?_
      have hp := Nat.mul_le_mul_right d.stride.toNat
        (show i ≤ d.len-1 by have := mem_range.mp hi'; omega)
      rw [ite_eq_left (by omega)]
      exact ih.2 _ (by omega)
    · intro j hj hj'
      have hp := Nat.mul_lt_mul_of_pos_right
        (show j < d.len-1 by have := mem_range.mp hj; omega) (show 0 < d.stride.toNat by omega)
      rw [ite_eq_left (by omega)]
      exact ih.2 _ (by omega)

theorem width_bound {d e : Digit} {ds : List Digit}
    (hc : (d::ds).IsChain separated) (he : e ∈ d::ds)
    (hm : span (d::ds) < (e.len:ℤ)*e.stride) :
    span (d::ds) + d.stride ≤ (e.len:ℤ)*e.stride := by
  induction ds generalizing d with
  | nil =>
    simp only [List.mem_singleton] at he
    subst e
    rw [span,span]; omega
  | cons f fs ih =>
    obtain ⟨hs,hc'⟩ := List.isChain_cons_cons.mp hc
    unfold separated at hs
    rw [span] at hm ⊢
    have := d.wid
    have := d.hstride
    rcases List.mem_cons.mp he with h|h
    · subst e
      rw [span] at hm
      have := f.wid
      have := span_nonneg fs
      omega
    · have := ih hc' h (by omega)
      omega

theorem along {d e : Digit} {ds : List Digit} (b : ℤ → ℝ)
    (hc : (d::ds).IsChain separated) (he : e ∈ d::ds)
    (hm : span (d::ds) < (e.len:ℤ)*e.stride)
    (step : ∀ u ∈ d::ds, ∀ v ∈ d::ds, separated u v → ∀ x, b x = 1 →
       x+(v.stride-(u.len:ℤ)*u.stride) < (u.len:ℤ)*u.stride →
       b (x+(v.stride-(u.len:ℤ)*u.stride)) = 1)
    {x : ℤ} (hb : b x = 1)
    (hx : x+(e.len:ℤ)*e.stride-span (d::ds)-d.stride < 2*d.stride) :
    b (x+(e.len:ℤ)*e.stride-span (d::ds)-d.stride) = 1 := by
  induction ds generalizing d x with
  | nil =>
    simp only [List.mem_singleton] at he
    subst e
    rw [span,span]
    convert hb using 2
    omega
  | cons f fs ih =>
    obtain ⟨hs,hc'⟩ := List.isChain_cons_cons.mp hc
    have hs' := hs
    unfold separated at hs'
    rw [span] at hm hx ⊢
    have := d.wid
    have := d.hstride
    have hf : e ∈ f::fs := by
      apply (List.mem_cons.mp he).resolve_left
      intro h
      subst e
      rw [span] at hm
      have := f.wid
      have := span_nonneg fs
      omega
    have hm' : span (f::fs) < (e.len:ℤ)*e.stride := by omega
    have := width_bound hc' hf hm'
    have hp := step d (by simp) f (by simp) hs x hb (by omega)
    have hi := ih hc' hf hm'
      (fun u hu v hv => step u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))
      hp (by omega)
    convert hi using 2
    omega
private theorem nonneg_coeff (ds : List Digit) (n : ℕ) : 0 ≤ ((ds.map poly).prod).coeff n := by
  induction ds generalizing n with
  | nil => simp [coeff_one]; split <;> omega
  | cons d ds ih =>
    rw [coeffs]
    exact sum_nonneg fun i _ => by split <;> first | exact ih _ | exact le_rfl

private theorem sub_leading (d : Digit) (ds : List Digit) (z : ℤ)
    (hz : z = 0 ∨ z = d.stride) :
    0 < (((d::ds).map poly).prod).coeff (span (d::ds)-z).toNat := by
  rcases hz with rfl|rfl
  · rw [sub_zero,(ends _).1]; norm_num
  have hl := d.hlen
  have hs := d.hstride
  have hn := span_nonneg ds
  have hi : (((d.len-2)*d.stride.toNat : ℕ) : ℤ) = (d.len:ℤ)*d.stride-2*d.stride := by
    rw [Nat.cast_mul,Int.toNat_of_nonneg hs.le,Nat.cast_sub hl,Nat.cast_ofNat,sub_mul]
  rw [span,coeffs]
  refine sum_pos' (fun i _ => by split <;> first | exact nonneg_coeff _ _ | exact le_rfl)
    ⟨d.len-2,mem_range.mpr (by omega),?_⟩
  rw [ite_eq_left (by omega),show
    ((d.len:ℤ)*d.stride-d.stride+span ds-d.stride).toNat-(d.len-2)*d.stride.toNat =
      (span ds).toNat by omega,(ends ds).1]
  norm_num

private theorem tail {f d e : Digit} {fs : List Digit} (hc : (f::fs).IsChain separated)
    (hd : d ∈ f::fs) (he : e ∈ f::fs) (hm : span (f::fs) < (e.len:ℤ)*e.stride) :
    ∃ l : List Digit, (d::l).IsChain separated ∧ e ∈ d::l ∧
      (∀ u ∈ d::l, u ∈ f::fs) ∧ span (d::l) ≤ span (f::fs) ∧
      span (f::fs)+f.stride ≤ span (d::l)+d.stride ∧
      ∀ z : ℤ, z = 0 ∨ z = d.stride →
      0 < (((f::fs).map poly).prod).coeff (span (d::l)-z).toNat := by
  induction fs generalizing f with
  | nil =>
    have h : d = f := by simpa using hd
    subst d
    exact ⟨[],hc,he,fun _ h => h,le_rfl,le_rfl,sub_leading _ _⟩
  | cons g gs ih =>
    rcases List.mem_cons.mp hd with rfl|hd'
    · exact ⟨g::gs,hc,he,fun _ h => h,le_rfl,le_rfl,sub_leading _ _⟩
    obtain ⟨hs,hc'⟩ := List.isChain_cons_cons.mp hc
    unfold separated at hs
    rw [span] at hm
    have := f.wid
    have := f.hstride
    have he' : e ∈ g::gs := by
      apply (List.mem_cons.mp he).resolve_left
      intro h
      subst e
      rw [span] at hm
      have := g.wid
      have := span_nonneg gs
      omega
    obtain ⟨l,hl,he'',hu,h1,h2,h3⟩ := ih hc' hd' he' (by omega)
    refine ⟨l,hl,he'',fun u h => List.mem_cons_of_mem _ (hu u h),?_,?_,?_⟩
    · have hx : span (f::g::gs) = (f.len:ℤ)*f.stride-f.stride+span (g::gs) := rfl; omega
    · have hx : span (f::g::gs) = (f.len:ℤ)*f.stride-f.stride+span (g::gs) := rfl; omega
    · intro z hz
      rw [coeffs]
      refine sum_pos' (fun i _ => by split <;> first | exact nonneg_coeff _ _ | exact le_rfl)
        ⟨0,mem_range.mpr (by have := f.hlen; omega),?_⟩
      simpa using h3 z hz

end Digit

namespace One
variable (D : One)

theorem length_eq (ds : List Digit)
    (hp : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) = (ds.map Digit.poly).prod) :
    D.u D.p = Digit.span ds := by
  have h (n : ℕ) : ((ds.map Digit.poly).prod).coeff n =
      ∑ i ∈ range (D.p+1), if n = (D.u i).toNat then (1:ℤ) else 0 := by
    rw [← hp]
    change lcoeff ℤ n _ = _
    rw [map_sum]
    simp only [lcoeff_apply,coeff_X_pow]
  obtain ⟨he,hz⟩ := Digit.ends ds
  have := Digit.span_nonneg ds
  have := D.hr
  have := D.ht
  have := D.lt_end
  rcases lt_trichotomy (D.u D.p) (Digit.span ds) with hlt|h0|hgt
  · rw [h,sum_eq_zero] at he
    · contradiction
    · intro i hi
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      rcases hi'.eq_or_lt with he'|hlt'
      · rw [he',ite_eq_right (by omega)]
      · have := D.sep hlt' le_rfl
        rw [ite_eq_right (by omega)]
  · exact h0
  · have hh := hz (D.u D.p).toNat (by omega)
    rw [h] at hh
    have ht : 0 < ∑ i ∈ range (D.p+1),
        if (D.u D.p).toNat = (D.u i).toNat then (1:ℤ) else 0 :=
      sum_pos' (fun _ _ => by split <;> omega) ⟨D.p,by simp,by simp⟩
    omega

/-- A return along any inner digit would force another one at distance
from the light position equal to a unit of the suffix progression product. -/
theorem gap_advance_inner (d e : Digit) (ds : List Digit) (hor : D.u D.p ≤ 2*D.t)
    (hp : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
      (ds.map Digit.poly).prod) (hc : ds.IsChain separated)
    (hd : d ∈ ds) (he : e ∈ ds) (hm : D.u D.p < (e.len:ℤ)*e.stride)
    (hs : separated d e) :
    D.b (D.t+2*d.stride-(e.len:ℤ)*e.stride) = 0 ∧
    D.b (D.t+d.stride-(e.len:ℤ)*e.stride) = 0 := by
  suffices h : ∀ a : ℤ, a = 0 ∨ a = d.stride →
      D.b (D.t+d.stride+a-(e.len:ℤ)*e.stride) = 0 by
    exact ⟨by simpa only [show D.t+d.stride+d.stride = D.t+2*d.stride by omega]
        using h d.stride (.inr rfl),by simpa using h 0 (.inl rfl)⟩
  intro a ha
  cases ds with
  | nil => simp at hd
  | cons f fs =>
    have hlen := D.length_eq _ hp
    rw [hlen] at hm
    obtain ⟨l,hl,he',hu,h1,h2,h3⟩ := Digit.tail hc hd he hm
    specialize h3 a ha
    have := d.wid
    have := e.wid
    have := d.hstride
    have := f.hstride
    have := D.lt_end
    unfold separated at hs
    rcases D.binary (show D.t+d.stride+a-(e.len:ℤ)*e.stride < D.t by omega) with h|h
    · exact h
    have hfinal := Digit.along D.b hl he' (by omega) (fun u hu' v hv hs' x hx hsmall => by
      obtain ⟨rest,hrest⟩ := split_digits (hu u hu') (hu v hv) hs'
      obtain ⟨hlt',w,hw,hbin,hflat⟩ := D.extract u v rest hs' hor (hp.trans hrest)
      let S : Strip := ⟨D,u,v,hs',hlt',w,hw,hbin,hflat⟩
      exact S.propagate hx hsmall) h (by omega)
    let z := Digit.span (d::l)-a
    have hz : 0 ≤ z := by
      unfold z
      rw [Digit.span]
      have := Digit.span_nonneg l
      omega
    have hi : ∃ i ≤ D.p, D.u i = z := by
      by_contra! hn
      rw [← hp] at h3
      change 0 < lcoeff ℤ z.toNat (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) at h3
      rw [map_sum] at h3
      apply h3.ne'
      refine sum_eq_zero fun i hi => ?_
      rw [lcoeff_apply,coeff_X_pow]
      have hip := Nat.le_of_lt_succ (mem_range.mp hi)
      have := hn i hip
      have hn' : 0 ≤ D.u i := by
        rcases Nat.eq_zero_or_pos i with h0|h0
        · rw [h0,D.u0]
        · exact D.hr.le.trans (D.ub hip h0)
      rw [ite_eq_right (by omega)]
    obtain ⟨i,hi,hi'⟩ := hi
    rw [show D.t+d.stride+a-(e.len:ℤ)*e.stride+(e.len:ℤ)*e.stride-
        Digit.span (d::l)-d.stride = D.t-D.u i by unfold z at hi'; omega] at hfinal
    have hpos := D.translated_diag D.b0 (by have := D.hr; omega)
    rw [add_zero] at hpos
    rcases Nat.eq_zero_or_pos i with h0|h0
    · rw [h0,D.u0,sub_zero] at hfinal
      linarith only [hpos,hfinal,D.ha]
    have hzero := D.unit_zero hfinal hi (Nat.zero_le D.p) h0.ne'
    rw [D.u0,sub_zero,sub_add_cancel] at hzero
    linarith only [hpos,hzero,D.small]

end One
end Letac
