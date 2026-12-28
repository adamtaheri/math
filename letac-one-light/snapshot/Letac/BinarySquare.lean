module
public import Letac.FirstReturn
public import Letac.GapAdvance
import Letac.Translated

/-! The three consecutive upper windows for a binary first factor.
The local square obstruction is applied after the exact coefficient
two steps after the second translate has been determined. -/
public section
noncomputable section
namespace Letac.Strip
open Finset

variable (S : Strip)

private theorem sqRow (hl : S.d.len = 2) (x : ℤ) :
    S.W x = S.w x + S.w (x-S.r) := by
  simp [W, hl, block, sum_range_succ]

private theorem sqShift (x : ℤ) :
    S.W x + S.W (x+S.v) ≤ 1 := by
  simpa [add_comm] using S.pair (x+S.v)

private theorem sqFull {x : ℤ} (hw : 0 < S.W (S.D.t+x)) :
    S.C x = 1 ∧ S.C (x+S.v) = 1 := by
  have fill (y : ℤ) (hy : 0 < S.T y) : S.C y = 1 := by
    apply (S.cbin y).resolve_left
    exact (add_pos_of_pos_of_nonneg hy (mul_nonneg S.D.ha.le (S.D.bn y))).ne'
  refine ⟨fill x (hw.trans_le (S.WT x)),fill _ ?_⟩
  have g := block.two (r := S.v) (L := S.e.len) (k := 1)
    S.e.hlen (by decide) S.Wn (S.D.t+(x+S.v))
  rw [Nat.cast_one,one_mul,show S.D.t+(x+S.v)-S.v = S.D.t+x by omega] at g
  unfold T
  linarith only [g, hw, S.Wn (S.D.t+(x+S.v))]

private theorem sqDiff {x : ℤ} (hw : 0 < S.W (S.D.t+x)) :
    S.W (S.D.t+x+S.v) = S.W (S.D.t+(x+S.v-S.N)) +
      S.D.a*(S.D.b x-S.D.b (x+S.v)) := by
  obtain ⟨h₀,h₁⟩ := S.sqFull hw
  have h := S.vdiff (x+S.v)
  rw [add_sub_cancel_right, h₀, h₁, ← add_assoc S.D.t x] at h
  linarith only [h]

private theorem sqUp {x : ℤ} (hw : 0 < S.W (S.D.t+x)) :
    S.D.a*(S.D.b x-S.D.b (x+S.v)) ≤ S.W (S.D.t+x+S.v) := by
  rw [S.sqDiff hw]
  exact le_add_of_nonneg_left (S.Wn _)

private theorem sqPrev {x : ℤ} (h : S.D.b (x-S.v) = 0)
    (hw : S.D.b (x-S.N) = 0)
    (hroom : x < S.N+S.v) (ha : S.D.a < 1/2) (hp : 0 < S.D.b x) :
    S.W (S.D.t+x) = 1-S.D.a*S.D.b x := by
  have a := S.windowValue ha hroom h
  simp only [hw,mul_zero,add_zero] at a
  rcases a with h'|h' <;> linarith only [h', S.Wn (S.D.t+x), mul_pos S.D.ha hp]

private theorem sqLight (n : ℤ) :
    S.W n + S.W (n-S.v) + S.D.a*S.D.b (n-S.D.t) ≤ 1 := by
  have h := block.two (r := S.v) (L := S.e.len) (k := 1) S.e.hlen (by decide) S.Wn n
  rw [Nat.cast_one,one_mul] at h
  have g := S.cbin (n-S.D.t)
  unfold C T at g
  rw [add_sub_cancel] at g
  rcases g with he|he <;> linarith only [he,h]

private theorem sqLeft (hl : S.d.len = 2)
    (ha : S.D.a < 1/2) (x : ℤ) (hN : x+S.r < S.N)
    (h0 : S.D.b x = 1-S.D.a+S.D.a^2)
    (h1 : S.D.b (x+S.r) = S.D.a-2*S.D.a^2)
    (hz : ∀ i : ℤ, -1 ≤ i → i ≤ 1 → S.D.b (x+i*S.r-S.v) = 0)
    (hzm : S.D.b (x-S.r) = 0) :
    S.w (S.D.t+x) > 1/2 ∧
    S.W (S.D.t+x+S.r+S.v) ≤ S.D.a*S.D.b (x+S.r) := by
  have r := S.hr
  have pos := S.D.ha
  have b0 : 0 < S.D.b x := by nlinarith only [h0,ha,sq_nonneg S.D.a]
  have b1 : 0 < S.D.b (x+S.r) := by nlinarith only [h1, mul_lt_mul_of_pos_left ha pos]
  have low := S.fullLower ha (show x < S.N by omega) (by simpa using hz 0 (by decide) (by decide)) b0
  have low1 := S.fullLower ha hN (by simpa using hz 1 (by decide) (by decide)) b1
  rw [← add_assoc] at low1
  have h1u : S.W (S.D.t+x+S.r+S.v) ≤ S.D.a*S.D.b (x+S.r) := by
    linarith only [low1, S.sqShift (S.D.t+x+S.r)]
  refine ⟨?_,h1u⟩
  have big : 1/2 < S.W (S.D.t+x) := by
    linarith only [low, ha, mul_le_of_le_one_right pos.le (S.D.bound x)]
  have up := S.sqUp (show 0 < S.W (S.D.t+x) by linarith only [big])
  have cap : S.D.b x + S.D.b (x+S.v) ≤ 1 := by
    linarith only [S.sqShift x, S.bW x, S.bW (x+S.v)]
  have comp : S.D.b (x+S.r) < S.D.b x-S.D.b (x+S.v) := by
    nlinarith only [cap,h0,h1,sq_nonneg (S.D.a-3/8)]
  have smaller : S.W (S.D.t+x+S.r+S.v) < S.W (S.D.t+x+S.v) :=
    h1u.trans_lt ((mul_lt_mul_of_pos_left comp pos).trans_le up)
  have pre := S.prev_binary (show x-S.r < S.N by omega) hzm
    (by simpa [sub_eq_add_neg] using hz (-1) (by decide) (by decide))
  rw [← add_sub_assoc] at pre
  have upnext := S.next (S.D.t+x+S.r+S.v)
  rw [show S.D.t+x+S.r+S.v-S.r=S.D.t+x+S.v by omega] at upnext
  have posleft : 0 < S.w (S.D.t+x+S.v-S.r) := by
    linarith only [upnext,smaller,S.sqRow hl (S.D.t+x+S.v), S.wn (S.D.t+x+S.r+S.v)]
  have zero : S.W (S.D.t+x-S.r) = 0 := by
    apply pre.resolve_right
    intro e
    have p := S.sqShift (S.D.t+x-S.r)
    rw [show S.D.t+x-S.r+S.v=S.D.t+x+S.v-S.r by omega] at p
    linarith only [e,p,posleft,S.wW (S.D.t+x+S.v-S.r)]
  linarith only [S.sqRow hl (S.D.t+x), big, zero,S.wW (S.D.t+x-S.r)]

private theorem sqMid (ha : S.D.a < 1/2) (x : ℤ)
    (hN : x+2*S.r < S.N+S.v)
    (h1 : S.D.b (x+S.r) = S.D.a-2*S.D.a^2)
    (h2 : S.D.b (x+2*S.r) = 1-2*S.D.a+3*S.D.a^2)
    (hb : S.D.b (x+2*S.r-S.D.t) = 1-S.D.a)
    (hw : S.D.b (x+2*S.r-S.N)=0) :
    S.W (S.D.t+x+2*S.r) > 1/2 ∧
    S.D.a*(S.D.b (x+2*S.r)-S.D.a*(1-S.D.a)) ≤ S.W (S.D.t+x+2*S.r+S.v) := by
  have pos := S.D.ha
  have low := S.next (x+2*S.r)
  rw [show x+2*S.r-S.r=x+S.r by omega] at low
  have large : 1-S.D.a*(1-S.D.a) ≤ S.W (x+2*S.r) := by
    linarith only [h1,h2,low,S.major (x+2*S.r),S.major (x+S.r)]
  have prior : S.D.b (x+2*S.r-S.v) = 0 := by
    have p := S.sqLight (x+2*S.r)
    rw [hb] at p
    linarith only [p,large,S.bW (x+2*S.r-S.v),S.D.bn (x+2*S.r-S.v)]
  have later : S.D.b (x+2*S.r+S.v) ≤ S.D.a*(1-S.D.a) := by
    linarith only [large,S.sqShift (x+2*S.r), S.bW (x+2*S.r+S.v)]
  have b2 : 0 < S.D.b (x+2*S.r) := by nlinarith only [h2, ha, sq_nonneg S.D.a]
  have lower := S.sqPrev prior hw hN ha b2
  have big : 1/2 < S.W (S.D.t+(x+2*S.r)) := by
    linarith only [lower,ha,mul_le_of_le_one_right pos.le (S.D.bound (x+2*S.r))]
  have up := S.sqUp (show 0 < S.W (S.D.t+(x+2*S.r)) by linarith only [big])
  rw [← add_assoc] at big up
  exact ⟨big, (mul_le_mul_of_nonneg_left (sub_le_sub_left later _) pos.le).trans up⟩

private theorem sqRight (ha : S.D.a < 1/2) {x : ℤ}
    (hw4 : S.D.b (x-S.N-S.D.t)=0)
    (hb : 1/2 < S.D.b (x-S.r))
    (hw : S.D.b (x-S.N) = 0) (hp : 0 < S.W (S.D.t+x))
    (hroom : x+S.v-S.N < S.N) :
    S.W (S.D.t+x+S.v) ≤ S.D.a*(1-S.D.b (x-S.r)) := by
  have hn : 2*S.v ≤ S.N := mul_le_mul_of_nonneg_right
    (show (2:ℤ) ≤ S.e.len by exact_mod_cast S.e.hlen) S.e.hstride.le
  have prior := S.next x
  have big : 1/2 < S.W x := by
    linarith only [prior,hb,S.major (x-S.r),S.wn x]
  have ht := S.D.ht
  have hr := S.D.hr
  have hv : 0 < S.v := S.e.hstride
  have near := S.windowValue ha (show x+S.v-S.N-S.D.t<S.N+S.v by omega)
    (by rwa [show x+S.v-S.N-S.D.t-S.v=x-S.N-S.D.t by omega])
  rw [add_sub_cancel,S.D.neg (x+S.v-S.N-S.D.t-S.N) (by omega),mul_zero,add_zero] at near
  have sm : S.W (x+S.v-S.N)=0 := by
    have bnd := mul_le_of_le_one_right S.D.ha.le (S.D.bound (x+S.v-S.N-S.D.t))
    rcases near with he|he
    · linarith only [he,S.Wn (x+S.v-S.N),mul_nonneg S.D.ha.le (S.D.bn (x+S.v-S.N-S.D.t))]
    · linarith only [he,big,S.topEnds x,bnd,ha]
  have hlast : S.D.b (x+S.v-S.N)=0 := by
    linarith only [sm,S.bW (x+S.v-S.N),S.D.bn (x+S.v-S.N)]
  have pre := S.prev_binary hroom hlast (by rwa [show x+S.v-S.N-S.v=x-S.N by omega])
  have zero := pre.resolve_right (by
    intro eq
    rw [show S.D.t+(x+S.v-S.N)=S.D.t+x+S.v-S.N by omega] at eq
    linarith only [eq, hp, S.topEnds (S.D.t+x)])
  rw [S.sqDiff hp,zero,zero_add]
  apply mul_le_mul_of_nonneg_left _ S.D.ha.le
  linarith only [prior,S.bound x,S.major x,S.major (x-S.r),S.D.bn (x+S.v)]

private theorem sqEnd {a : ℝ} (ha : 0 < a) (hne : a * 3 ≠ 1)
    (h : a*((1-2*a+3*a^2)-a*(1-a)) ≤
      a*(a-2*a^2)+a*(1-(1-2*a+3*a^2))) : False := by
  have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  linarith only [h, mul_pos ha hp]

/-- The two neighboring upper blocks cannot support the middle one.
Only the displayed values and zeros are used beyond the strip hypotheses. -/
theorem binary_square_all
    (hl : S.d.len = 2) (hr : S.r = S.D.r) (hv : 2*S.r < S.v)
    (hN : 2*S.D.t + S.r < S.N) (hw4 : S.D.b (S.D.t+3*S.r-S.N)=0)
    (ha : S.D.a < 1/2)
    (h0 : S.D.b (2*S.D.t) = 1-S.D.a+S.D.a^2)
    (h1 : S.D.b (2*S.D.t+S.r) = S.D.a-2*S.D.a^2)
    (h2 : S.D.b (2*S.D.t+2*S.r) = 1-2*S.D.a+3*S.D.a^2)
    (hz : ∀ i : ℤ, -1 ≤ i → i ≤ 1 → S.D.b (2*S.D.t+i*S.r-S.v) = 0)
    (hzm : S.D.b (2*S.D.t-S.r) = 0)
    (hb : S.D.b (S.D.t+2*S.r) = 1-S.D.a)
    (hw2 : S.D.b (2*S.D.t+2*S.r-S.N)=0)
    (hw3 : S.D.b (2*S.D.t+3*S.r-S.N)=0) : False := by
  have r := S.hr
  have ht := S.D.ht
  obtain ⟨big0,up1⟩ := S.sqLeft hl ha _ hN h0 h1 hz hzm
  obtain ⟨big2,up2⟩ := S.sqMid ha (2*S.D.t) (by omega) h1 h2
    (by rwa [show 2*S.D.t+2*S.r-S.D.t=S.D.t+2*S.r by omega]) hw2
  let n := S.D.t+2*S.D.t
  have hp : 0 < S.W (S.D.t+(2*S.D.t+3*S.r)) := by
    have k1 := S.next (n+S.r)
    rw [add_sub_cancel_right] at k1
    have k2 := S.sqRow hl (n+2*S.r)
    rw [show n+2*S.r-S.r=n+S.r by omega] at k2
    have k3 := S.next (n+3*S.r)
    rw [show n+3*S.r-S.r=n+2*S.r by omega] at k3
    rw [← add_assoc]
    change 0 < S.W (n+3*S.r)
    change S.w n > 1/2 at big0
    change S.W (n+2*S.r) > 1/2 at big2
    linarith only [k1,k2,k3,S.wn (n+3*S.r),S.bound (n+S.r),big0,big2]
  have hb2 : 1/2 < S.D.b (2*S.D.t+3*S.r-S.r) := by
    rw [show 2*S.D.t+3*S.r-S.r=2*S.D.t+2*S.r by omega]
    nlinarith only [h2,sq_nonneg (S.D.a-1/3)]
  have hn : 2*S.v ≤ S.N := mul_le_mul_of_nonneg_right
    (show (2:ℤ) ≤ S.e.len by exact_mod_cast S.e.hlen) S.e.hstride.le
  have up3 := S.sqRight ha
    (by rwa [show 2*S.D.t+3*S.r-S.N-S.D.t=S.D.t+3*S.r-S.N by omega])
    hb2 hw3 hp (by omega)
  rw [show 2*S.D.t+3*S.r-S.r=2*S.D.t+2*S.r by omega, ← add_assoc S.D.t] at up3
  let m := n+2*S.r+S.v
  have mid : S.W m ≤ S.W (n+S.r+S.v)+S.W (n+3*S.r+S.v) := by
    have k3 := S.next (n+3*S.r+S.v)
    rw [show n+3*S.r+S.v-S.r=m by unfold m; omega] at k3
    rw [S.sqRow hl m,show m-S.r=n+S.r+S.v by unfold m; omega]
    linarith only [k3,S.wn (n+3*S.r+S.v), S.wW (n+S.r+S.v)]
  have ne := S.D.no_reciprocal 3 (by decide)
  norm_num at ne
  apply sqEnd S.D.ha ne
  rw [h1] at up1
  rw [h2] at up2 up3
  exact up2.trans (mid.trans (add_le_add up1 up3))

theorem binary_square
    (hl : S.d.len = 2) (hr : S.r = S.D.r) (hv : 4*S.r < S.v)
    (hN : 2*S.D.t + S.r < S.N) (hN' : S.D.t+3*S.r < S.N)
    (ha : S.D.a < 1/2)
    (h0 : S.D.b (2*S.D.t) = 1-S.D.a+S.D.a^2)
    (h1 : S.D.b (2*S.D.t+S.r) = S.D.a-2*S.D.a^2)
    (h2 : S.D.b (2*S.D.t+2*S.r) = 1-2*S.D.a+3*S.D.a^2)
    (hz : ∀ i : ℤ, -1 ≤ i → i ≤ 1 → S.D.b (2*S.D.t+i*S.r-S.v) = 0)
    (hzm : S.D.b (2*S.D.t-S.r) = 0)
    (hb : S.D.b (S.D.t+2*S.r) = 1-S.D.a)
    (hw2 : S.D.b (2*S.D.t+2*S.r-S.N)=0)
    (hw3 : S.D.b (2*S.D.t+3*S.r-S.N)=0) : False := by
  have := S.hr
  apply S.binary_square_all hl hr (by omega) hN _ ha h0 h1 h2 hz hzm hb hw2 hw3
  exact S.D.neg _ (by omega)

end Letac.Strip

namespace Letac.One
open Finset Polynomial

private theorem sqSpan {u : Digit} {ds : List Digit} (hu : u ∈ ds) :
    u.stride ≤ Digit.span ds := by
  induction ds with
  | nil => simp at hu
  | cons d ds ih =>
    rw [Digit.span]
    have := d.hstride
    have := d.wid
    have := Digit.span_nonneg ds
    rcases List.mem_cons.mp hu with h|h
    · rw [h]; omega
    · have := ih h; omega

private theorem sqPairSpan {u v : Digit} {ds : List Digit}
    (hu : u ∈ ds) (hv : v ∈ ds) (hs : separated u v) :
    u.stride+v.stride ≤ Digit.span ds := by
  induction ds with
  | nil => simp at hu
  | cons d ds ih =>
    rw [Digit.span]
    have := d.hstride
    have := d.wid
    rcases List.mem_cons.mp hu with h|h <;> rcases List.mem_cons.mp hv with k|k
    · subst u v; unfold separated at hs; omega
    · rw [h]; have := sqSpan k; omega
    · rw [k]; have := sqSpan h; omega
    · have := ih h k; omega

variable (D : One)

/-- Two adjacent wrap positions and the light predecessor of the latter vanish.
This holds even when there are only two progression factors. -/
theorem binary_square_wrap_all {d e : Digit} {ds : List Digit}
    (hc : (d::ds).IsChain separated) (he : e ∈ d::ds)
    (hr : d.stride = D.r)
    (hor : 2*D.t < D.u D.p)
    (hm : D.u D.p < (e.len:ℤ)*e.stride)
    (hp : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) = ((d::ds).map Digit.poly).prod)
    (hb0 : 0 < D.b (2*D.t)) (hb1 : 0 < D.b (2*D.t+D.r)) :
    D.b (2*D.t+2*D.r-(e.len:ℤ)*e.stride)=0 ∧ D.b (2*D.t+3*D.r-(e.len:ℤ)*e.stride)=0 ∧
    D.b (D.t+3*D.r-(e.len:ℤ)*e.stride)=0 := by
  let N := (e.len:ℤ)*e.stride
  have hlen := D.length_eq _ hp
  rw [hlen] at hm
  have gap := Digit.width_bound hc he hm
  have ht := D.ht
  have hp' := D.hr
  have rise (x : ℤ) (hx : x+N ≤ 2*D.t+3*D.r) (hpos : 0 < D.b (x+N-2*D.r)) :
      D.b x ≠ 1 := by
    intro h
    unfold N at hx hpos
    have hnon : 0 ≤ x := by
      by_contra! hu
      exact one_ne_zero (h.symm.trans (D.neg _ hu))
    have hend := Digit.along D.b hc he hm (fun u hu v hv hs y hy hsmall => by
      have hut : u.stride ≤ D.t := by
        by_contra! hut
        have := u.wid
        have hu' : u ∈ ds := (List.mem_cons.mp hu).resolve_left (by intro heq; rw [heq] at hut; omega)
        have hv' : v ∈ ds := (List.mem_cons.mp hv).resolve_left (by
          intro heq; unfold separated at hs; rw [heq] at hs; omega)
        have := sqPairSpan hu' hv' hs
        have := d.wid
        unfold separated at hs
        have hlen1 := hlen
        rw [Digit.span] at hlen1
        omega
      obtain ⟨rest,hrest⟩ := split_digits hu hv hs
      obtain ⟨_,w,hw,hbin,hflat⟩ := D.extract_of_le u v rest hs hut (hp.trans hrest)
      let S : Strip := ⟨D,u,v,hs,hut,w,hw,hbin,hflat⟩
      exact S.propagate hy hsmall) h (by omega)
    have hz := D.unit_zero hend (i:=D.p) (k:=1) le_rfl D.hp (by
      intro heq; rw [heq,D.u1] at hor; omega)
    rw [D.u1, show x+(e.len:ℤ)*e.stride-Digit.span (d::ds)-d.stride+D.u D.p-D.r =
      x+(e.len:ℤ)*e.stride-2*D.r by omega] at hz
    exact hpos.ne' hz
  have htr : 0 < D.b (D.t+D.r) := by
    have hstep := D.translated D.b0 (by omega) D.hp (by decide : 0 < 1)
    simp [D.u1,D.u0] at hstep
    exact hstep.symm ▸ D.ha
  have hl : D.b (D.t+3*D.r-N) = 0 := by
    apply (D.binary (by unfold N; omega : D.t+3*D.r-N < D.t)).resolve_right
    apply rise _ (by omega)
    rwa [show D.t+3*D.r-N+N-2*D.r=D.t+D.r by omega]
  refine ⟨?_,?_,hl⟩
  · apply (D.binary (by omega : 2*D.t+2*D.r-(e.len:ℤ)*e.stride < D.t)).resolve_right
    apply rise _ (by unfold N; omega)
    rwa [show 2*D.t+2*D.r-(e.len:ℤ)*e.stride+N-2*D.r=2*D.t by unfold N; omega]
  · have hi := D.low_binary (by unfold N; omega : D.t+3*D.r-N < D.r) hl
    rw [show D.t+(D.t+3*D.r-N)=2*D.t+3*D.r-(e.len:ℤ)*e.stride by unfold N; omega] at hi
    apply hi.resolve_right
    apply rise _ (by unfold N; omega)
    rwa [show 2*D.t+3*D.r-(e.len:ℤ)*e.stride+N-2*D.r=2*D.t+D.r by unfold N; omega]

end Letac.One
