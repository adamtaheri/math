module
public import Letac.Strip
/-! Propagation for an arbitrary pair of extracted digits. -/
@[expose] public section
noncomputable section
namespace Letac.Strip

variable (S : Strip)

theorem side {x : ℤ} (hx : S.D.b x = 1) :
    S.D.b (x-S.r) = 0 ∧ S.D.b (x-S.last) = 0 ∧ S.D.b (x+S.r) = 0 ∧
    S.D.b (x+S.r-S.v) = 0 ∧ S.D.b (x+S.v) = 0 ∧ S.D.b (x+S.v-S.last) = 0 := by
  have h : 1 ≤ S.w x := hx ▸ S.major x
  have h1 : 1 ≤ S.W (x+S.r) := by
    have hp := S.next (x+S.r)
    rw [add_sub_cancel_right] at hp
    linarith only [hp,h,S.wn (x+S.r)]
  have h2 : S.W (x+S.v) ≤ 0 := by
    have hp := S.pair (x+S.v)
    rw [add_sub_cancel_right] at hp
    linarith only [hp,h,S.wW x]
  refine ⟨le_antisymm ?_ (S.D.bn _),le_antisymm ?_ (S.D.bn _),le_antisymm ?_ (S.D.bn _),
    le_antisymm ?_ (S.D.bn _),le_antisymm ?_ (S.D.bn _),le_antisymm ?_ (S.D.bn _)⟩
  · linarith only [S.next x,S.bound x,S.major (x-S.r),h]
  · linarith only [S.ends x,S.bound x,S.major (x-S.last),h]
  · have hp := S.next (x+S.r)
    rw [add_sub_cancel_right] at hp
    linarith only [hp,h,S.bound (x+S.r),S.major (x+S.r)]
  · linarith only [S.pair (x+S.r),h1,S.bW (x+S.r-S.v)]
  · exact (S.bW _).trans h2
  · linarith only [S.ends (x+S.v),S.wn (x+S.v),h2,S.major (x+S.v-S.last)]

theorem inner {x : ℤ} (hx : S.D.b x = 1) (hlt : x < S.width) :
    S.W (S.D.t+x) = 1-S.D.a ∧ S.w (S.D.t+x) = 1-S.D.a := by
  have hv := S.hv
  have hr := S.hr
  have h := S.early (show x < S.v by omega)
  rw [hx,mul_one] at h
  have hw : S.W (S.D.t+x) = 1-S.D.a := by
    rcases h with h|h <;> linarith only [h,S.Wn (S.D.t+x),S.D.ha]
  refine ⟨hw,?_⟩
  have hb := S.zeroEarly (show x-S.r < S.v by omega) (S.side hx).1
  rw [← add_sub_assoc] at hb
  have hc := S.binary (S.D.t+x-S.width) (by omega)
  have hd := S.diff (S.D.t+x)
  rcases hb with hb|hb <;> rcases hc with hc|hc <;>
    linarith only [hd,hw,hb,hc,S.D.ha,S.D.small,S.wn (S.D.t+x),S.wW (S.D.t+x)]

private theorem upper {x : ℤ} (hx : S.D.b x = 1) (hlt : x < S.width) :
    S.w (S.D.t+x+S.v-S.last) = S.D.a := by
  have hv := S.hv
  have hr := S.hr
  have hl : S.r ≤ S.width-S.r := S.hlast
  obtain ⟨-, -,h1,h2,h3,-⟩ := S.side hx
  obtain ⟨hw,hw'⟩ := S.inner hx hlt
  have hu : S.W (S.D.t+x+S.v) = S.D.a := by
    have h := S.flat (S.D.t+x+S.v)
    rw [show S.D.t+x+S.v-S.D.t = x+S.v by omega,h3,mul_zero] at h
    have hc := cutBlock (w := S.W) (k := 2) S.e.hlen S.Wn le_rfl (fun j hj => S.Wbinary (by
      have := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ j by omega) S.e.hstride.le
      unfold v at *
      omega)) h
    simp only [block, Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.cast_zero,
      zero_mul,sub_zero,Nat.cast_one,one_mul,add_zero] at hc
    change S.W _ + S.W (_-S.v) = 0 ∨ S.W _ + S.W (_-S.v) = 1 at hc
    rw [add_sub_cancel_right] at hc
    rcases hc with hc|hc <;> linarith only [hw,hc,S.Wn (S.D.t+x+S.v),S.D.small]
  have hn : S.W (S.D.t+x+S.r) = 1 := by
    rw [add_assoc]
    apply S.full (by omega) h1 h2
    rw [← add_assoc]
    have hh := S.next (S.D.t+x+S.r)
    rw [add_sub_cancel_right] at hh
    linarith only [hh,hw',S.wn (S.D.t+x+S.r),S.D.small]
  have h0 := S.pair (S.D.t+x+S.v+S.r)
  rw [show S.D.t+x+S.v+S.r-S.v = S.D.t+x+S.r by omega,hn] at h0
  have hd := S.diff (S.D.t+x+S.v+S.r)
  rw [add_sub_cancel_right,show S.D.t+x+S.v+S.r-S.width = S.D.t+x+S.v-S.last by
    unfold last; omega] at hd
  linarith only [h0,hd,hu,S.wW (S.D.t+x+S.v+S.r),S.wn (S.D.t+x+S.v+S.r),
    S.Wn (S.D.t+x+S.v+S.r)]

private theorem landing {x y : ℤ} (hx : S.D.b x = 1) (hy : y = x + (S.v - S.width))
    (hlt : y < S.width) : S.w (S.D.t+(y-S.last)) = S.D.a * (1-S.D.b y) := by
  have hv := S.hv
  have hr := S.hr
  have hl : S.r ≤ S.width-S.r := S.hlast
  have he : S.last = S.width-S.r := rfl
  have hu := S.upper hx (by omega)
  rw [show S.D.t+x+S.v-S.last = S.D.t+(y+S.r) by omega] at hu
  have hn : S.W (S.D.t+(y+S.r)) = 1 := by
    obtain ⟨-,hb,-,-,-,hc⟩ := S.side hx
    rw [show x+S.v-S.last = y+S.r by omega] at hc
    rw [show x-S.last = y+S.r-S.v by omega] at hb
    apply S.full (by omega) hc hb
    linarith only [hu,S.wW (S.D.t+(y+S.r)),S.D.ha]
  have hd := S.diff (S.D.t+(y+S.r))
  rw [show S.D.t+(y+S.r)-S.r = S.D.t+y by omega,
    show S.D.t+(y+S.r)-S.width = S.D.t+(y-S.last) by omega,hu,hn] at hd
  have hc := S.early (show y < S.v by omega)
  rcases hc with hc|hc
  · linarith only [hc,hd,S.wn (S.D.t+(y-S.last)),S.D.small,
      mul_nonneg S.D.ha.le (S.D.bn y)]
  · linarith only [hc,hd]

private theorem finish {y : ℤ} (hy : y < S.width)
    (he : S.w (S.D.t+(y-S.last)) = S.D.a * (1-S.D.b y)) : S.D.b y = 1 := by
  have hz : y-S.last < S.r := by unfold last; omega
  have hc := S.low hz
  rcases S.D.binary (hz.trans_le S.ht) with h|h
  · rw [h,mul_zero,add_zero] at hc
    rcases hc with hc|hc
    · exact (sub_eq_zero.mp ((mul_eq_zero.mp (he.symm.trans hc)).resolve_left S.D.ha.ne')).symm
    · linarith only [he,hc,S.D.small,mul_nonneg S.D.ha.le (S.D.bn y)]
  · have hb : S.D.b y = 0 := le_antisymm (by
      linarith only [S.ends y,S.major (y-S.last),h,S.bound y,S.major y]) (S.D.bn _)
    rw [h,mul_one] at hc
    rw [hb,sub_zero,mul_one] at he
    have ha := S.D.no_reciprocal 2 (by decide)
    norm_num at ha
    rcases hc with hc|hc
    · linarith only [hc,he,S.D.ha]
    · exact (ha (by linarith only [hc,he])).elim

/-- An offset carrying the full partner weight propagates by the excess of the
upper stride over the lower digit width. The cutoff belongs to this pair. -/
theorem propagate {x : ℤ} (hx : S.D.b x = 1) (hy : x + (S.v - S.width) < S.width) :
    S.D.b (x + (S.v - S.width)) = 1 :=
  S.finish hy (S.landing hx rfl hy)

end Letac.Strip
