module
public import Letac.Return
import Letac.Early
import Letac.Runs
import Letac.Cross

/-! A second occurrence of the large weight at the width of the
first progression cannot occur in a sufficiently wide last strip. -/
public section
noncomputable section
namespace Letac.Strip
open Finset
variable (S : Strip)

private theorem intstep {a b c d : ℝ} (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (hd : d = a+b-c) (hn : 0 ≤ d) (hu : d < 2) :
    d = 0 ∨ d = 1 := by
  rcases ha with h|h <;> rcases hb with g|g <;> rcases hc with f|f <;>
    first | left; linarith | right; linarith

theorem windowValue (ha : S.D.a < 1/2)
    {x : ℤ} (hx : x < S.N+S.v) (hz : S.D.b (x-S.v) = 0) :
    S.W (S.D.t+x) + S.D.a*S.D.b x + S.D.a*S.D.b (x-S.N) = 0 ∨
    S.W (S.D.t+x) + S.D.a*S.D.b x + S.D.a*S.D.b (x-S.N) = 1 := by
  have hp := S.D.ha
  have e := S.vdiff x
  rw [hz,mul_zero] at e
  apply intstep (S.early (by omega : x-S.N < S.v)) (S.cbin x) (S.cbin (x-S.v))
  · linarith only [e]
  · exact add_nonneg (add_nonneg (S.Wn _) (mul_nonneg hp.le (S.D.bn _)))
      (mul_nonneg hp.le (S.D.bn _))
  · linarith only [ha,S.bound (S.D.t+x),
      mul_le_of_le_one_right hp.le (S.D.bound x),
      mul_le_of_le_one_right hp.le (S.D.bound (x-S.N))]

theorem topEnds (n : ℤ) : S.W n + S.W (n+S.v-S.N) ≤ 1 := by
  have hh := S.e.hlen
  have hb := block.two (r := S.v) (L := S.e.len) (k := S.e.len-1)
    (by omega) (by omega) S.Wn n
  rw [Nat.cast_sub (by omega),Nat.cast_one,sub_mul,one_mul,
    show n-((S.e.len:ℤ)*S.v-S.v) = n+S.v-S.N by unfold N; omega] at hb
  have hc : S.T (n-S.D.t) + S.D.a*S.D.b (n-S.D.t) ≤ 1 := by
    change S.C _ ≤ _
    rcases S.cbin (n-S.D.t) with h|h <;> linarith only [h]
  unfold T at hc
  rw [add_sub_cancel] at hc
  linarith only [hb,hc,mul_nonneg S.D.ha.le (S.D.bn (n-S.D.t))]

theorem neighbors {x : ℤ} (h : S.W x = 1) :
    S.D.b (x-S.v) = 0 ∧ S.D.b (x+S.v) = 0 ∧ S.D.b (x+S.v-S.N) = 0 := by
  have hp := S.pair (x+S.v)
  rw [add_sub_cancel_right] at hp
  refine ⟨?_,?_,?_⟩
  · linarith only [S.pair x,h,S.bW (x-S.v),S.D.bn (x-S.v)]
  · linarith only [hp,h,S.bW (x+S.v),S.D.bn (x+S.v)]
  · linarith only [S.topEnds x,h,S.bW (x+S.v-S.N),S.D.bn (x+S.v-S.N)]

theorem bothWindows {x : ℤ} (hx : x < S.N+S.v)
    (hz : S.D.b (x-S.v) = 0) (hu : S.D.b (x+S.v) = 0)
    (hl : S.D.b (x+S.v-S.N) = 0) (hw : 0 < S.W (S.D.t+x)) :
    S.W (S.D.t+x) + S.W (S.D.t+x+S.v) = 1 := by
  have hn : 2*S.v ≤ S.N := mul_le_mul_of_nonneg_right
    (show (2:ℤ) ≤ S.e.len by exact_mod_cast S.e.hlen) S.e.hstride.le
  have e := S.vdiff x
  have f := S.vdiff (x+S.v)
  have g := S.vdiff (x+S.v-S.N)
  rw [hz,mul_zero] at e
  rw [hu,add_sub_cancel_right,mul_zero,← add_assoc S.D.t x] at f
  rw [hl,show x+S.v-S.N-S.v=x-S.N by omega,mul_zero] at g
  have h := S.pair (S.D.t+x+S.v)
  rw [add_sub_cancel_right] at h
  have h1 : S.C (x+S.v-S.N) = 0 ∨ S.C (x+S.v-S.N) = 1 := S.cbin _
  have h2 : S.C (x-S.N) = 0 ∨ S.C (x-S.N) = 1 := S.cbin _
  have hv := S.Wbinary (by omega : S.D.t+(x+S.v-S.N-S.N)<S.D.t)
  have hc := S.cbin (x+S.v)
  have hd := S.cbin (x-S.v)
  have he := S.early (by omega : x-S.N<S.v)
  have pos := add_pos_of_pos_of_nonneg hw (S.Wn (S.D.t+x+S.v))
  have h3 : ∃ j : ℤ, S.W (S.D.t+x) + S.W (S.D.t+x+S.v) = j := by
    have one {b : ℝ} (o : b = 0 ∨ b = 1) : ∃ k : ℤ, b = k := by
      rcases o with o|o
      · exact ⟨0, by simp [o]⟩
      · exact ⟨1, by simp [o]⟩
    obtain ⟨j₁,t₁⟩ := one h1
    obtain ⟨j₂,t₂⟩ := one h2
    obtain ⟨j₃,t₃⟩ := one hv
    obtain ⟨j₄,t₄⟩ := one hc
    obtain ⟨j₅,t₅⟩ := one hd
    obtain ⟨j₆,t₆⟩ := one he
    use j₁-j₂+j₃+j₄-j₅+j₆
    push_cast
    linarith only [t₁,t₂,t₃,t₄,t₅,t₆,e,f,g]
  obtain ⟨k,hk⟩ := h3
  have lo : (0:ℝ) < k := hk ▸ pos
  have hi : (k:ℝ) ≤ 1 := by linarith only [hk,h]
  have a : (0:ℤ) < k := by exact_mod_cast lo
  have b : k ≤ 1 := by exact_mod_cast hi
  rw [hk,show k=1 by omega,Int.cast_one]


private theorem gapBelow {x : ℤ} (hx : x < S.D.t+S.v)
    (hw : 0 < S.W x) : S.D.b (x-S.v) = 0 := by
  rcases S.D.binary (show x-S.v < S.D.t by omega) with h|h
  · exact h
  · linarith only [h,hw,S.pair x,S.bW (x-S.v)]

private theorem fullStart {z : ℤ} (hz : z < S.v) (hb : S.D.b z = 0)
    (hp : 0 < S.D.b (S.D.t+z)) : S.W (S.D.t+z) = 1 :=
  (S.zeroEarly hz hb).resolve_left (hp.trans_le (S.bW _)).ne'

theorem fullLower {x : ℤ} (ha : S.D.a < 1/2) (hx : x < S.N)
    (hz : S.D.b (x-S.v) = 0) (hb : 0 < S.D.b x) :
    S.W (S.D.t+x) = 1-S.D.a*S.D.b x := by
  have hv := S.e.hstride
  have h := S.windowValue ha (by unfold v; omega : x < S.N+S.v) hz
  simp only [S.D.neg (x-S.N) (by omega),mul_zero,add_zero] at h
  have hp := mul_pos S.D.ha hb
  rcases h with h|h <;> linarith only [hp,S.Wn (S.D.t+x),h]

theorem leftEntry (hr : S.r = S.D.r) (ha : S.D.a < 1/2)
    (ht : S.D.t+S.r < S.N)
    (hc : S.D.b (S.D.t-S.v) = 0 ∧ S.D.b (S.D.t+S.v) = 0 ∧
      S.D.b (S.D.t+S.v-S.N) = 0 ∧ S.D.b (S.D.t-S.r) = 0 ∧
      S.D.b (S.D.t-S.r-S.v) = 0) :
    S.w (S.D.t+S.D.t) = 1-S.D.a*(1-S.D.a) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hc
  have hrv : S.r < S.v := by
    have := S.hlast
    have := S.hv
    unfold last at *
    have := S.hr
    omega
  have hrp := S.hr
  have hap := S.D.ha
  have hs := S.D.low_unit S.D.hr S.D.b0
  rw [add_zero] at hs
  have hrb : S.D.b S.r = 0 := by
    simpa [hr,S.D.u1,S.D.u0] using
      S.D.unit_zero S.D.b0 S.D.hp (Nat.zero_le _) (by decide : 1 ≠ 0)
  have hsr : S.D.b (S.D.t+S.r) = S.D.a := by rw [hr,S.D.at_r]
  have hW := S.fullStart hrv hrb (hsr.symm ▸ hap)
  have h0 := S.fullLower ha (by omega : S.D.t < S.N) h₁ (by linarith only [hs,ha])
  rw [hs] at h0
  have h1 := S.fullLower ha ht (S.neighbors hW).1 (hsr.symm ▸ hap)
  rw [hsr,← add_assoc] at h1
  have hp : 0 < S.W (S.D.t+S.D.t) := by nlinarith only [ha,hap,h0,sq_nonneg S.D.a]
  have hH := S.bothWindows (by omega : S.D.t < S.N+S.v) h₁ h₂ h₃ hp
  have hprev := S.prev_binary (by omega : S.D.t-S.r < S.N) h₄ h₅
  rw [← add_sub_assoc] at hprev
  have hzero : S.W (S.D.t+S.D.t-S.r) = 0 := by
    apply hprev.resolve_right
    intro h
    set q := S.D.t+S.D.t
    have hpair := S.pair (q+S.v-S.r)
    rw [show q+S.v-S.r-S.v=q-S.r by omega] at hpair
    have hnext := S.next (q+S.r+S.v)
    rw [show q+S.r+S.v-S.r=q+S.v by omega] at hnext
    have hpair' := S.pair (q+S.r+S.v)
    rw [add_sub_cancel_right] at hpair'
    linarith only [h,hpair,hnext,hpair',h0,h1,hH,S.diff (q+S.v),
      S.wn (q+S.v-S.width),S.wn (q+S.r+S.v),
      mul_pos hap (show 0 < 1-2*S.D.a by linarith only [ha])]
  linarith only [hzero,h0,S.diff (S.D.t+S.D.t),S.wW (S.D.t+S.D.t),
    S.wn (S.D.t+S.D.t-S.width)]

private theorem nextEntries (ha : S.D.a < 1/2)
    (ht : S.D.t+S.r < S.N)
    (hcycle : S.D.b (S.D.t+S.width) = 1-S.D.a)
    (hb : S.D.b S.width = 0) (hlast : S.D.b (S.D.t+S.last) = 0)
    (h0 : S.w (S.D.t+S.D.t) = 1-S.D.a*(1-S.D.a)) :
    0 < S.w (S.D.t+(S.D.t+S.width)) ∧
    S.D.a*(1-S.D.a) ≤ S.w (S.D.t+(S.D.t+S.width)+S.v) := by
  set x := S.D.t+S.width
  set q := S.D.t+x
  have hr := S.hr
  have hv := S.hv
  have hpos := S.D.ha
  have hpos' : 0 < 1-S.D.a := by linarith only [ha]
  have hq : q-S.r = S.D.t+(S.D.t+S.last) := by unfold last; omega
  have hx : S.D.t+S.last < S.N+S.v := by unfold last; omega
  have hs := S.D.low_unit S.D.hr S.D.b0
  rw [add_zero] at hs
  have hlow := S.ends (S.D.t+S.last)
  rw [add_sub_cancel_right] at hlow
  have hprev := S.gapBelow (by unfold last; omega : S.D.t+S.last < S.D.t+S.v)
    (by linarith only [hlow,S.wn (S.D.t+S.last),S.major S.D.t,hs,hpos'])
  have hc := S.windowValue ha hx hprev
  rw [hlast,mul_zero,add_zero,← hq] at hc
  have he := S.ends (q-S.r)
  rw [show q-S.r-S.last = S.D.t+S.D.t by unfold last; omega] at he
  have hfull : S.W (q-S.r) = 1 := by
    rcases S.D.binary (show S.D.t+S.last-S.N < S.D.t by
      unfold last
      have hl : S.v ≤ S.N :=
        le_mul_of_one_le_left S.e.hstride.le (by have := S.e.hlen; omega)
      omega) with b|b <;> simp only [b] at hc <;> rcases hc with c|c <;>
      linarith only [c,he,h0,hpos,ha,S.wn (q-S.r),mul_self_pos.mpr hpos.ne']
  obtain ⟨e,f,g⟩ := S.neighbors (S.fullStart hv hb (by linarith only [hcycle,hpos']))
  have hz := S.windowValue ha (by omega : x < S.N+S.v) e
  rw [hcycle] at hz
  have haux := mul_pos hpos hpos'
  have haux' := mul_le_of_le_one_right hpos.le (S.D.bound (x-S.N))
  have haux'' := mul_nonneg hpos.le (S.D.bn (x-S.N))
  have h := hz.resolve_left (by linarith only [haux,haux'',S.Wn q])
  have hp : 0 < S.W q := by linarith only [h,haux',ha,sq_nonneg S.D.a]
  constructor
  · have d := S.diff q
    rw [show q-S.width=S.D.t+S.D.t by omega,h0] at d
    linarith only [d,hfull,h,haux',mul_pos hpos' (show 0 < 1-2*S.D.a by linarith only [ha])]
  · have heq := S.bothWindows (by omega : x < S.N+S.v) e f g hp
    have hp' := S.pair (q+S.v-S.r)
    rw [show q+S.v-S.r-S.v=q-S.r by omega] at hp'
    linarith only [h,haux'',heq,S.diff (q+S.v),hp',hfull,S.wn (q+S.v-S.width)]

/-- Two consecutive shifts cannot both have a nonzero correction from
the previous period. The large lower coefficient persists through both. -/
theorem exclude_cycle (hr : S.r = S.D.r) (hl : 3 ≤ S.d.len)
    (ha : S.D.a < 1/2) (ht : S.D.t+S.r < S.N)
    (hc : S.Clear S.D.t)
    (hcycle : S.D.b (S.D.t+S.width) = 1-S.D.a)
    (hb : S.D.b S.width = 0) (hlast : S.D.b (S.D.t+S.last) = 0) : False := by
  set x := S.D.t+S.width
  set q := S.D.t+x
  have hrp := S.hr
  have hap := S.D.ha
  have hv := S.hv
  have hvN : 2*S.v ≤ S.N :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast S.e.hlen) S.e.hstride.le
  have hrw : 2*S.r ≤ S.width :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast S.d.hlen) S.hr.le
  obtain ⟨hL,hH⟩ := S.nextEntries ha ht hcycle hb hlast (S.leftEntry hr ha ht
    ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2.1⟩)
  have he : ∃ k : ℕ, (k = 1 ∨ k = 2) ∧ S.D.b (x+(k:ℤ)*S.r-S.N) = 0 ∧
      S.D.b (x+(k:ℤ)*S.r-S.N-S.v) = 0 := by
    rcases S.D.binary (show x+S.r-S.N < S.D.t by omega) with h|h
    · exact ⟨1,Or.inl rfl,by simpa using h,S.D.neg _ (by simp; omega)⟩
    · have he := S.D.unit_zero h S.D.hp (Nat.zero_le _) (by decide : 1 ≠ 0)
      rw [S.D.u0,S.D.u1,← hr] at he
      have hside := (S.side (x := x+S.r-S.N) h).2.2.2.1
      exact ⟨2,Or.inr rfl,by convert he using 2; omega,by convert hside using 2; omega⟩
  obtain ⟨k,hk,hwrap,hwrap'⟩ := he
  set y := x+(k:ℤ)*S.r
  have hy : y < S.D.t+2*S.v := by rcases hk with h|h <;> simp only [y,h] <;> omega
  have keep (n : ℤ) : S.w (n+(k:ℤ)*S.r) + S.w n ≤ S.W (n+(k:ℤ)*S.r) := by
    simpa [W] using block.two (r := S.r) (L := S.d.len) (k := k) (by omega)
      (by omega) S.wn (n+(k:ℤ)*S.r)
  have kx := keep x
  have kq := keep q
  rw [show q+(k:ℤ)*S.r=S.D.t+y by omega] at kq
  have kv := keep (q+S.v)
  rw [show q+S.v+(k:ℤ)*S.r=S.D.t+y+S.v by omega] at kv
  have hby : S.D.b y ≤ S.D.a := by
    linarith only [kx,S.major y,S.major x,hcycle,S.bound y]
  have hyv : S.D.b (y-S.v) = 0 := by
    have hv' := S.early (by omega : y-S.v-S.D.t < S.v)
    rw [add_sub_cancel] at hv'
    rcases hv' with h|h
    · linarith only [h,S.bW (y-S.v),S.D.bn (y-S.v),
        mul_nonneg hap.le (S.D.bn (y-S.v-S.D.t))]
    · linarith only [h,S.pair y,kx,hcycle,S.major x,S.wn y,ha,
        mul_le_of_le_one_right hap.le (S.D.bound (y-S.v-S.D.t))]
  have hw := S.prev_binary (by omega : y-S.N < S.N) hwrap hwrap'
  have hvd := S.vdiff y
  rw [hyv,mul_zero] at hvd
  have hyz : S.W (S.D.t+y)+S.D.a*S.D.b y = 0 ∨ S.W (S.D.t+y)+S.D.a*S.D.b y = 1 := by
    apply intstep hw (S.cbin y) (S.cbin (y-S.v))
    · linarith only [hvd]
    · exact add_nonneg (S.Wn _) (mul_nonneg hap.le (S.D.bn _))
    · linarith only [S.bound (S.D.t+y),ha,mul_le_of_le_one_right hap.le (S.D.bound y)]
  have hp := S.pair (S.D.t+y+S.v)
  rw [add_sub_cancel_right] at hp
  rcases hyz with h|h
  · linarith only [kq,hL,h,S.wn (S.D.t+y),mul_nonneg hap.le (S.D.bn y)]
  · linarith only [h,hp,kv,hH,S.wn (S.D.t+y+S.v),mul_le_mul_of_nonneg_left hby hap.le,
      mul_pos hap (show 0 < 1-2*S.D.a by linarith only [ha])]

end Letac.Strip
