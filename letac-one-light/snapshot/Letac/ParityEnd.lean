module
public import Letac.Return

/-! A pulse on the even offsets cannot survive until offset twice the
light distance. At that point the shifted windows require more weight
than remains one step later. -/
public section
noncomputable section
namespace Letac.Strip
open Finset
variable (S : Strip)

private theorem capacity (x : ℤ) :
    S.T x + S.D.a*S.D.b x ≤ 1 := by
  rcases S.cbin x with h|h <;> unfold C at h <;> linarith only [h]

private theorem around (n : ℤ) :
    S.W n + S.W (n+S.v-S.N) ≤ 1 := by
  have hh := S.e.hlen
  have hb := block.two (r := S.v) (L := S.e.len) (k := S.e.len-1)
    (by omega) (by omega) S.Wn n
  rw [Nat.cast_sub (by omega),Nat.cast_one,sub_mul,one_mul,
    show n-((S.e.len:ℤ)*S.v-S.v) = n+S.v-S.N by unfold N; omega] at hb
  have hc := S.capacity (n-S.D.t)
  unfold T at hc
  rw [add_sub_cancel] at hc
  linarith only [hb,hc,mul_nonneg S.D.ha.le (S.D.bn (n-S.D.t))]

private theorem shift_full {x : ℤ} (h : 0 < S.W (S.D.t+x)) :
    S.C x = 1 ∧ S.C (x+S.v) = 1 := by
  have hC (y : ℤ) (hy : 0 < S.T y) : S.C y = 1 := by
    apply (S.cbin y).resolve_left
    unfold C
    intro hc
    linarith only [hc,hy,mul_nonneg S.D.ha.le (S.D.bn y)]
  refine ⟨hC _ (h.trans_le (S.WT x)), hC _ ?_⟩
  have hb := block.two (r := S.v) (L := S.e.len) (k := 1)
    S.e.hlen (by decide) S.Wn (S.D.t+(x+S.v))
  rw [Nat.cast_one,one_mul,show S.D.t+(x+S.v)-S.v = S.D.t+x by omega] at hb
  unfold T
  linarith only [h,hb,S.Wn (S.D.t+(x+S.v))]

private theorem fill_at {x : ℤ} (hx : x < S.N) (hb : 0 < S.D.b x) (h0 : S.D.b (x-S.v) = 0) :
    S.T x = 1 - S.D.a*S.D.b x ∧ S.W (S.D.t+x) = S.T x := by
  have hp := mul_pos S.D.ha hb
  have hc : S.C x = 1 := (S.cbin x).resolve_left (by
    unfold C
    linarith only [hp,S.WT x,S.Wn (S.D.t+x)])
  have ht : S.T x = 1-S.D.a*S.D.b x := by unfold C at hc; linarith
  have h := S.vdiff x
  rw [hc,h0,mul_zero] at h
  have hb' := S.Wbinary (show S.D.t+(x-S.N) < S.D.t by omega)
  refine ⟨ht,?_⟩
  rcases S.cbin (x-S.v) with h3|h3 <;> rcases hb' with h4|h4 <;>
    linarith only [h,h3,h4,hp,S.WT x,S.Wn (S.D.t+x),ht]

private theorem tail_at (hr : S.r = 2) (hL : 3 ≤ S.d.len)
    (hzero' : ∀ x : ℤ, 0 < x → x < 2*S.D.t → (2:ℤ) ∣ x → S.D.b x = 0) :
    let x := 2*S.D.t
    S.T x - S.F x = S.D.a ∨ S.T x - S.F x = 1-S.D.a ∨ S.T x - S.F x = 1 := by
  let k := S.D.t.toNat
  let x := (k:ℤ)*S.r
  have hk : 0 < k := by have := S.D.ht; have := S.D.hr; unfold k; omega
  have hbin (j : ℕ) (hj : 0 < j) (hj' : j < k) : S.D.b ((j:ℤ)*S.r) = 0 := by
    unfold k at hj'
    rw [hr]
    exact hzero' _ (by omega) (by omega) (by omega)
  have hzero : S.T 0 = 1-S.D.a := by
    have h := S.cbin 0
    unfold C at h
    have hn := S.WT 0
    rw [S.D.b0,mul_one] at h
    rcases h with h|h <;> linarith only [hn,S.Wn (S.D.t+0),h,S.D.ha]
  have hstart : S.F 0 = 1-S.D.a := by
    have ht := S.D.translated_diag S.D.b0 (by have := S.D.hr; omega)
    have h1 := S.wF 0
    have h2 : S.F 0 ≤ S.T 0 := by rw [← S.swap]; exact block.first (by omega) S.Fn _
    linarith only [h1,h2,S.major (S.D.t+0),ht,hzero]
  have ht := pulse S.hr hL S.D.ha S.D.small S.Fn hstart ((S.swap 0).trans hzero) hk
    (fun j hj hj' => by
      have h := S.cbin ((j:ℤ)*S.r)
      unfold C at h
      rw [hbin j hj hj',mul_zero,add_zero] at h
      rw [S.swap]; exact h)
  dsimp only at ht
  rw [S.swap] at ht
  change S.T x - S.F x = S.D.a ∨
    (S.T x - S.F x = 1-S.D.a ∧ 0 < S.F (x-S.r)) ∨ S.T x - S.F x = 1 at ht
  rw [show x = 2*S.D.t by unfold x k; rw [hr]; omega] at ht
  exact ht.imp_right fun h => h.imp_left And.left

private theorem wrap_zero {j : ℤ} (hj : j < S.N)
    (h0 : S.D.b (j+S.v-S.N) = 0) (h : 0 < S.W (S.D.t+j)) :
    S.W (S.D.t+(j+S.v-S.N)) = 0 := by
  have hv : 2*S.v ≤ S.N := mul_le_mul_of_nonneg_right
    (show (2:ℤ) ≤ S.e.len by exact_mod_cast S.e.hlen) S.e.hstride.le
  have := S.e.hstride
  apply (S.prev_binary (by unfold v at *; omega) h0 (S.D.neg _ (by omega))).resolve_right
  intro he
  rw [show S.D.t+(j+S.v-S.N) = S.D.t+j+S.v-S.N by omega] at he
  linarith only [S.around (S.D.t+j),h,he]

private theorem next_le (n : ℤ) : S.w n ≤ S.W (n+S.r) := by
  have h := S.next (n+S.r)
  rw [add_sub_cancel_right] at h
  linarith only [h,S.wn (n+S.r)]

private theorem forced_shift {x : ℤ}
    (hroom : x+S.r < S.N)
    (hleft : S.W (S.D.t+(x-S.r)) = 1)
    (hw : 0 < S.w (S.D.t+x))
    (hgap : S.D.b (x+S.r+S.v-S.N) = 0) :
    S.D.b x ≤ S.D.b (x+S.v) + S.D.b (x+S.r) := by
  have he := S.pair (S.D.t+(x+S.v)-S.r)
  rw [show S.D.t+(x+S.v)-S.r-S.v = S.D.t+(x-S.r) by omega,hleft] at he
  have hdiff := S.diff (S.D.t+(x+S.v))
  obtain ⟨h1,h2⟩ := S.shift_full (hw.trans_le (S.wW _))
  have hshift := S.vdiff (x+S.v)
  rw [add_sub_cancel_right,h1,h2] at hshift
  have hlu : S.D.a*(S.D.b x-S.D.b (x+S.v)) ≤ S.w (S.D.t+(x+S.v)) := by
    linarith only [hshift,hdiff,he,S.Wn (S.D.t+(x+S.v-S.N)),S.wn (S.D.t+(x+S.v)-S.width)]
  have hn : 0 < S.W (S.D.t+(x+S.r)) := by
    rw [← add_assoc]
    exact hw.trans_le (S.next_le _)
  obtain ⟨h3,h4⟩ := S.shift_full hn
  have hs := S.vdiff (x+S.r+S.v)
  rw [add_sub_cancel_right,h3,h4,S.wrap_zero hroom hgap hn] at hs
  have hn' := S.next_le (S.D.t+(x+S.v))
  rw [show S.D.t+(x+S.v)+S.r = S.D.t+(x+S.r+S.v) by omega] at hn'
  apply le_of_mul_le_mul_left _ S.D.ha
  linarith only [hlu,hn',hs,mul_nonneg S.D.ha.le (S.D.bn (x+S.r+S.v))]

theorem parity_end (hr : S.r = 2) (hL : 3 ≤ S.d.len) (hroom : 2*S.D.t+2 < S.N)
    (hzero : ∀ x : ℤ, 0 < x → x < 2*S.D.t → (2:ℤ) ∣ x → S.D.b x = 0)
    (hprev : S.D.b (2*S.D.t-2-S.v) = 0)
    (hval : S.D.b (2*S.D.t) = 1-S.D.a+S.D.a^2)
    (hgap : S.D.b (S.D.t+2+S.v-S.N) = 0)
    (ha : S.D.b (S.D.t+2) = S.D.a) : False := by
  let x := 2*S.D.t
  have ht : 2 ≤ S.D.t := hr ▸ S.ht
  change S.D.b x = _ at hval
  change S.D.b (x-2-S.v) = 0 at hprev
  change x+2 < S.N at hroom
  have hdiag := S.D.translated_diag S.D.b0 (by have := S.D.hr; omega)
  rw [add_zero] at hdiag
  have hx : S.D.t+S.D.t = x := by unfold x; omega
  have hw : S.W (x+2) + S.D.a*S.D.a ≤ 1 := by
    have h := S.capacity (S.D.t+2)
    have hw' := S.WT (S.D.t+2)
    rw [← add_assoc,hx] at hw'
    rw [ha] at h
    linarith only [h,hw']
  have hup : S.D.b x ≤ S.W (x+2) := by
    rw [← hr]
    exact (S.major _).trans (S.next_le _)
  have half : 2*S.D.a ≤ 1 := by
    apply le_of_mul_le_mul_left _ S.D.ha
    linarith only [hw,hup,hval]
  have hq : 3 ≤ 4*S.D.b x := by nlinarith only [hval,sq_nonneg (2*S.D.a-1)]
  have hq' : S.D.b x < 1 := by
    linarith only [hval,mul_pos S.D.ha (sub_pos.mpr S.D.small)]
  have hprevv : S.D.b (x-S.v) = 0 := by
    have h := S.capacity S.D.t
    rw [hdiag] at h
    have hp := block.two (r := S.v) (L := S.e.len) (k := 1)
      S.e.hlen (by decide) S.Wn x
    rw [Nat.cast_one,one_mul] at hp
    unfold T at h
    rw [hx] at h
    linarith only [h,hp,S.bW x,S.bW (x-S.v),S.D.bn (x-S.v),hval]
  obtain ⟨hval',hw'⟩ := S.fill_at (by omega : x < S.N) (by linarith only [hq]) hprevv
  have ht' := S.tail_at hr hL hzero
  change S.T x - S.F x = S.D.a ∨ S.T x - S.F x = 1-S.D.a ∨ S.T x - S.F x = 1 at ht'
  have hp : 0 < S.T x - S.F x := by
    rcases ht' with h|h|h <;> linarith only [h,S.D.ha,S.D.small]
  have hleft : S.W (S.D.t+(x-S.r)) = 1 := by
    have hz : S.D.b (x-S.r) = 0 := hzero _ (by unfold x; omega) (by unfold x; omega)
      (by unfold x; omega)
    apply (S.prev_binary (x := x-S.r) (by omega) hz (by rwa [hr])).resolve_left
    intro he
    rw [← add_sub_assoc] at he
    linarith only [hw',hp,he,S.diff (S.D.t+x),S.wF x,S.wn (S.D.t+x-S.width)]
  have hpos : 0 < S.w (S.D.t+x) := by
    have hf := S.visible hw' 0 (by simpa using S.wW)
    simp only [sub_zero] at hf
    have hlt := mul_lt_mul_of_pos_left hq' S.D.ha
    have hpos := mul_pos S.D.ha (show 0 < S.D.b x by linarith only [hq])
    rcases ht' with h|h|h <;> linarith only [hf,hval',h,half,hlt,hpos,S.Fn x]
  have hblock := S.wrap_zero (j := S.D.t+2) (by unfold x at hroom; omega) hgap
    (by rw [← add_assoc,hx]; linarith only [hq,hup])
  rw [show S.D.t+(S.D.t+2+S.v-S.N) = x+S.r+S.v-S.N by omega] at hblock
  have hz : S.D.b (x+S.r+S.v-S.N) = 0 := by
    linarith only [S.bW (x+S.r+S.v-S.N),hblock,S.D.bn (x+S.r+S.v-S.N)]
  have hb := S.forced_shift (x := x) (by omega) hleft hpos hz
  have hv := S.pair (x+S.v)
  rw [add_sub_cancel_right] at hv
  have hl := S.next (x+S.r)
  rw [add_sub_cancel_right] at hl
  linarith only [hb,hq,hv,S.bW x,S.bW (x+S.v),hl,S.major (x+S.r),S.major x,S.bound (x+S.r)]

end Letac.Strip
