module
public import Letac.BinaryLow

/-! If the light precedes the first positive unit, all windows needed for
the square inequality fit below three times the last stride. -/
public section
noncomputable section
namespace Letac.Short
variable (S : Short)

private theorem trim {n : ℤ} (hn : n < 3*S.v) (hz : S.b (n-2*S.v-S.t)=0) :
    S.V n + S.V (n-S.v) + S.a*S.b (n-S.t)=0 ∨
    S.V n + S.V (n-S.v) + S.a*S.b (n-S.t)=1 := by
  have hv := S.hv
  have ht := S.ht
  have hr := S.hr
  have hb := cutBlock (w:=S.V) (k:=2) S.hQ S.Vn
    (mul_nonneg S.ha.le (S.bn (n-S.t))) (fun j hj => by
      rcases hj.eq_or_lt with rfl|hj'
      · simpa [hz] using S.below (n-2*S.v) (by omega)
      · have := mul_le_mul_of_nonneg_right (show (3:ℤ) ≤ j by omega) (show 0 ≤ S.v by omega)
        simpa [S.neg (n-(j:ℤ)*S.v-S.t) (by omega)] using S.below (n-(j:ℤ)*S.v) (by omega)) (S.flat n)
  simpa [block,Finset.sum_range_succ] using hb

private theorem clean {n : ℤ} (hn : n < 3*S.v) (hz : S.b (n-2*S.v-S.t)=0)
    (hz' : S.b (n-S.v-S.t)=0) (hp : 0 < S.V n ∨ 0 < S.b (n-S.t)) :
    S.V n = 1-S.a*S.b (n-S.t) := by
  have hv := S.hv
  have ht := S.ht
  have hr := S.hr
  have h2 : S.V (n-2*S.v) = 0 ∨ S.V (n-2*S.v) = 1 := by
    simpa [hz] using S.below (n-2*S.v) (by omega)
  have h1 := S.trim (n:=n-S.v) (by omega) (S.neg _ (by omega))
  rw [show n-S.v-S.v=n-2*S.v by omega,hz',mul_zero,add_zero] at h1
  have hn1 := S.Vn (n-S.v)
  have hp' : 0 < S.V n + S.a*S.b (n-S.t) := hp.elim
    (fun h => add_pos_of_pos_of_nonneg h (mul_nonneg S.ha.le (S.bn _)))
    (fun h => add_pos_of_nonneg_of_pos (S.Vn _) (mul_pos S.ha h))
  rcases S.trim hn hz with h|h
  · linarith only [hp',hn1,h]
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> linarith only [hp',hn1,h,h1,h2]

private theorem clean2 {n : ℤ} (hn : n < 2*S.v)
    (hz' : S.b (n-S.v-S.t)=0) (hp : 0 < S.V n ∨ 0 < S.b (n-S.t)) :
    S.V n = 1-S.a*S.b (n-S.t) := by
  have := S.ht
  have := S.hr
  have := S.hv
  exact S.clean (by omega) (S.neg _ (by omega)) hz' hp

private theorem shadow {n : ℤ} (hn : n < 2*S.v+S.t) (hp : 1/2 < S.V n) :
    S.b (n-S.v) = 0 := by
  have hv := S.hv
  have ht := S.ht
  have hr := S.hr
  by_contra h
  have hb := (lt_of_le_of_ne (S.bn _) (Ne.symm h)).trans_le (S.bV _)
  have hu := S.clean2 (n:=n-S.v) (by omega) (S.neg _ (by omega)) (.inl hb)
  linarith only [hp,hu,S.pair n,S.half,mul_le_of_le_one_right S.ha.le (S.bb (n-S.v-S.t))]

private theorem no_shadow {n : ℤ} (hn : n-S.v < S.t) (hp : 0 < S.V n) :
    S.b (n-S.v) = 0 := by
  apply (S.early _ hn).resolve_right
  intro h
  linarith only [hp,h,S.bV (n-S.v),S.pair n]

private theorem above (n : ℤ) : S.V n + S.V (n+S.v) ≤ 1 := by
  simpa [add_comm] using S.pair (n+S.v)

private theorem lift (n : ℤ) : S.G n ≤ S.V (n+S.r) := by
  rw [V,add_sub_cancel_right]
  exact le_add_of_nonneg_left (S.Gn _)

private theorem values
    (he : S.b (S.t+2*S.r)=1-S.a → S.G (2*S.t+2*S.r)<1 →
      S.G (2*S.t+2*S.r)=S.b (2*S.t+2*S.r)) :
    S.b (2*S.t) = 1-S.a+S.a^2 ∧
    S.b (2*S.t+S.r) = S.a-2*S.a^2 ∧
    S.b (2*S.t+2*S.r) = 1-2*S.a+3*S.a^2 ∧
    S.b (2*S.t-S.r) = 0 := by
  have ht := S.ht
  have hr := S.hr
  have hv := S.hv
  obtain ⟨_,_,hf,hf'⟩ := S.lowFront
  have ht1 := S.low.2
  rw [V,add_sub_cancel_right,hf',S.same _ (by omega)] at hf
  rw [S.same _ (by omega)] at hf'
  have hb : S.b S.t = 1-S.a := by linarith only [hf]
  have w0 : S.V (2*S.t)=1-S.a+S.a^2 := by
    have p := S.below (2*S.t) (by omega)
    rw [show 2*S.t-S.t=S.t by omega,hb] at p
    rcases p with h|h <;>
      linarith only [h,S.Vn (2*S.t),mul_pos S.ha (show 0 < 1-S.a by linarith only [S.half])]
  have z : S.b (2*S.t-S.r)=0 := by
    apply (S.early _ (by omega)).resolve_right
    intro h
    rw [V] at w0
    linarith only [w0,h,S.major (2*S.t-S.r),S.Gn (2*S.t),
      mul_pos S.ha (show 0 < 1-S.a by linarith only [S.half])]
  have g0 : S.G (2*S.t) = 1-S.a+S.a^2 := by
    rw [V,S.same (2*S.t-S.r) (by omega),z,add_zero] at w0
    exact w0
  have g1 : S.G (2*S.t+S.r) = S.a-2*S.a^2 := by
    have p := S.clean2 (n:=2*S.t+S.r) (by omega) (S.neg _ (by omega))
      (.inr (by rw [show 2*S.t+S.r-S.t=S.t+S.r by omega,hf']; exact S.ha))
    rw [V,add_sub_cancel_right,g0,show 2*S.t+S.r-S.t=S.t+S.r by omega,hf'] at p
    linarith only [p]
  have g2 : S.G (2*S.t+2*S.r)=1-2*S.a+3*S.a^2 := by
    have h : 0 < S.b (S.t+2*S.r) := by linarith only [ht1,S.half]
    have q := S.no_shadow (by omega) (h.trans_le (S.bV _))
    have p := S.clean2 (n:=2*S.t+2*S.r) (by omega)
      (by rwa [show 2*S.t+2*S.r-S.v-S.t=S.t+2*S.r-S.v by omega])
      (.inr (by rwa [show 2*S.t+2*S.r-S.t=S.t+2*S.r by omega]))
    rw [V,show 2*S.t+2*S.r-S.r=2*S.t+S.r by omega,g1,
      show 2*S.t+2*S.r-S.t=S.t+2*S.r by omega,ht1] at p
    linarith only [p]
  rw [S.same _ (by omega)] at g0
  rw [S.peel _ (by omega) (by linarith only [g1,S.half,sq_nonneg S.a])] at g1
  rw [he ht1 (by linarith only [g2,mul_lt_mul_of_pos_left S.half S.ha,S.ha])] at g2
  exact ⟨g0,g1,g2,z⟩

private theorem high {x : ℤ} (hx : x < 2*S.v)
    (hz : S.b (x-S.v)=0) (hb : 0 < S.b x) :
    1/2 < S.V (S.t+x) ∧ S.V (S.t+x+S.v) ≤ S.a*S.b x := by
  have := S.ht
  have := S.hr
  have := S.hv
  have h := S.clean (n:=S.t+x) (by omega) (S.neg _ (by omega))
    (by rwa [show S.t+x-S.v-S.t=x-S.v by omega])
    (.inr (by rw [add_sub_cancel_left]; exact hb))
  rw [add_sub_cancel_left] at h
  exact ⟨by linarith only [h,S.half,mul_le_of_le_one_right S.ha.le (S.bb x)],
    by linarith only [h,S.above (S.t+x)]⟩

private theorem upper {x : ℤ} (h : 1/2 < S.V (S.t+x)) :
    S.a*(S.b x-S.b (x+S.v)) ≤ S.V (S.t+x+S.v) := by
  have p := S.up (show 0 < S.V (S.t+x) by linarith only [h])
  rwa [add_sub_cancel_left,show S.t+x+S.v-S.t=x+S.v by omega] at p

private theorem left
    (h0 : S.b (2*S.t) = 1-S.a+S.a^2)
    (h1 : S.b (2*S.t+S.r) = S.a-2*S.a^2)
    (hz : S.b (2*S.t-S.r) = 0) :
    1/2 < S.G (3*S.t) ∧ S.V (3*S.t+S.r+S.v) ≤ S.a*S.b (2*S.t+S.r) := by
  have ht := S.ht
  have hr := S.hr
  have hv := S.hv
  have p0 : 0 < S.b (2*S.t) := by linarith only [h0,S.half,sq_nonneg S.a]
  have p1 : 0 < S.b (2*S.t+S.r) := by
    linarith only [h1,mul_lt_mul_of_pos_left S.half S.ha]
  obtain ⟨lo,-⟩ := S.high (by omega) (S.neg _ (by omega)) p0
  have low := S.upper lo
  rw [show S.t+2*S.t=3*S.t by omega] at lo low
  have zs := S.no_shadow (n:=2*S.t+S.r) (by omega) (p1.trans_le (S.bV _))
  have cap := (S.high (by omega) zs p1).2
  rw [show S.t+(2*S.t+S.r)=3*S.t+S.r by omega] at cap
  refine ⟨?_,cap⟩
  have comp : S.b (2*S.t+S.r) < S.b (2*S.t)-S.b (2*S.t+S.v) := by
    linarith only [h0,h1,S.above (2*S.t),S.bV (2*S.t),S.bV (2*S.t+S.v),
      sq_nonneg (S.a-3/8)]
  have lt : S.V (3*S.t+S.r+S.v) < S.V (3*S.t+S.v) :=
    cap.trans_lt ((mul_lt_mul_of_pos_left comp S.ha).trans_le low)
  have step := S.lift (3*S.t+S.v)
  rw [show 3*S.t+S.v+S.r=3*S.t+S.r+S.v by omega] at step
  have hpos := step.trans_lt lt
  rw [V] at hpos
  have prev := S.below (3*S.t-S.r) (by omega)
  rw [show 3*S.t-S.r-S.t=2*S.t-S.r by omega,hz,mul_zero,add_zero] at prev
  have none := prev.resolve_right (by
    intro he
    have p := S.above (3*S.t-S.r)
    rw [show 3*S.t-S.r+S.v=3*S.t+S.v-S.r by omega] at p
    linarith only [p,he,hpos,S.GV (3*S.t+S.v-S.r)])
  rw [V] at lo
  linarith only [lo,none,S.GV (3*S.t-S.r)]

private theorem middle
    (h1 : S.b (2*S.t+S.r) = S.a-2*S.a^2)
    (h2 : S.b (2*S.t+2*S.r) = 1-2*S.a+3*S.a^2)
    (hp : 1/2 < S.b (2*S.t+2*S.r)) :
    1/2 < S.V (3*S.t+2*S.r) ∧
    S.a*(S.b (2*S.t+2*S.r)-S.a*(1-S.a)) ≤ S.V (3*S.t+2*S.r+S.v) := by
  have ht := S.ht
  have hr := S.hr
  have hv := S.hv
  have zs := S.shadow (by omega : 2*S.t+2*S.r < 2*S.v+S.t)
    (hp.trans_le (S.bV _))
  have lo := (S.high (by omega) zs (by linarith only [hp])).1
  have up := S.upper lo
  rw [show S.t+(2*S.t+2*S.r)=3*S.t+2*S.r by omega] at lo up
  refine ⟨lo,le_trans ?_ up⟩
  apply mul_le_mul_of_nonneg_left _ S.ha.le
  apply sub_le_sub_left
  have e := S.above (2*S.t+2*S.r)
  rw [V,show 2*S.t+2*S.r-S.r=2*S.t+S.r by omega] at e
  linarith only [h1,h2,e,S.major (2*S.t+S.r),S.major (2*S.t+2*S.r),S.bV (2*S.t+2*S.r+S.v)]

private theorem right (lo : 1/2 < S.G (3*S.t)) (mid : 1/2 < S.V (3*S.t+2*S.r))
    (hp : 1/2 < S.b (2*S.t+2*S.r)) :
    S.V (3*S.t+3*S.r+S.v) ≤ S.a*(1-S.b (2*S.t+2*S.r)) := by
  have ht := S.ht
  have hr := S.hr
  have hv := S.hv
  have hi : 0 < S.V (3*S.t+3*S.r) := by
    have e := S.bound (3*S.t+S.r)
    rw [V,add_sub_cancel_right] at e
    rw [V,show 3*S.t+2*S.r-S.r=3*S.t+S.r by omega] at mid
    have u := S.lift (3*S.t+2*S.r)
    rw [show 3*S.t+2*S.r+S.r=3*S.t+3*S.r by omega] at u
    linarith only [u,mid,e,lo]
  have h := S.lift (2*S.t+2*S.r)
  rw [show 2*S.t+2*S.r+S.r=2*S.t+3*S.r by omega] at h
  have hz := S.shadow (by omega) (hp.trans_le ((S.major _).trans h))
  have hw := S.wrap (by linarith only [hp])
  have hc := S.clean (by omega)
    (by rwa [show 3*S.t+3*S.r-2*S.v-S.t=2*S.t+3*S.r-2*S.v by omega])
    (by rwa [show 3*S.t+3*S.r-S.v-S.t=2*S.t+3*S.r-S.v by omega]) (.inl hi)
  rw [show 3*S.t+3*S.r-S.t=2*S.t+3*S.r by omega] at hc
  have cap := S.bound (2*S.t+3*S.r)
  rw [V,show 2*S.t+3*S.r-S.r=2*S.t+2*S.r by omega] at cap
  have sm : S.b (2*S.t+3*S.r) ≤ 1-S.b (2*S.t+2*S.r) := by
    linarith only [cap,S.major (2*S.t+3*S.r),S.major (2*S.t+2*S.r)]
  linarith only [hc,S.above (3*S.t+3*S.r),mul_le_mul_of_nonneg_left sm S.ha.le]

private theorem adjacent (x : ℤ) : S.V x ≤ S.V (x-S.r)+S.V (x+S.r) := by
  rw [V]
  linarith only [S.GV (x-S.r),S.lift x]

/-- The lower blocks at the third translate force incompatible
upper capacities, irrespective of the number of remaining digits. -/
theorem contra
    (he : S.b (S.t+2*S.r)=1-S.a → S.G (2*S.t+2*S.r)<1 →
      S.G (2*S.t+2*S.r)=S.b (2*S.t+2*S.r)) : False := by
  obtain ⟨h0,h1,h2,hz⟩ := S.values he
  have hp : 1/2 < S.b (2*S.t+2*S.r) := by
    linarith only [h2,sq_nonneg (S.a-1/3)]
  obtain ⟨lo,u1⟩ := S.left h0 h1 hz
  obtain ⟨mid,u2⟩ := S.middle h1 h2 hp
  have u3 := S.right lo mid hp
  have key := S.adjacent (3*S.t+2*S.r+S.v)
  rw [show 3*S.t+2*S.r+S.v-S.r=3*S.t+S.r+S.v by omega,
    show 3*S.t+2*S.r+S.v+S.r=3*S.t+3*S.r+S.v by omega] at key
  rw [h1] at u1
  rw [h2] at u2 u3
  have hpos := mul_pos S.ha (sq_pos_of_ne_zero (sub_ne_zero.mpr S.third))
  linarith only [key,u1,u2,u3,hpos]

end Letac.Short
