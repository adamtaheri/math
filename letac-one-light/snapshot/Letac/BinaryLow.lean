module
public import Letac.BinaryWeak
import Letac.Strip

/-! Low indices and a possible wrap when the extra label
lies below the first positive unit label. -/
public section
noncomputable section
namespace Letac.Short

variable (S : Short)

private theorem lowShift (n : ℤ) : S.V n + S.V (n+S.v) ≤ 1 := by
  simpa [add_comm] using S.pair (n+S.v)

private theorem lowRear (n : ℤ) : S.G (n-S.r) ≤ S.V n :=
  le_add_of_nonneg_left (S.Gn _)

private theorem lowStep (n : ℤ) : S.b n ≤ S.V (n+S.r) := by
  have h := S.lowRear (n+S.r)
  rw [add_sub_cancel_right] at h
  exact (S.major _).trans h

private theorem lowEarly (x : ℤ) (hx : x < S.t) :
    S.G x = 0 ∨ S.G x = 1 := by
  have := S.ht
  have := S.hr
  rw [S.same _ (by omega)]
  exact S.early x hx

private theorem lowVal (x : ℤ) (hx : x < S.v) :
    S.V (S.t+x) + S.a * S.b x = 0 ∨ S.V (S.t+x) + S.a * S.b x = 1 := by
  have ht := S.ht
  have hr := S.hr
  have hv := S.hv
  have h : block S.v S.Q S.V (S.t+x) + S.a * S.b x ∈ ({0,1}:Set ℝ) := by
    have hh := S.cbin (S.t+x)
    unfold C at hh
    rw [add_sub_cancel_left] at hh
    exact hh
  have he := cutBlock (k:=1) (by have := S.hQ; omega : 1 ≤ S.Q)
    S.Vn (mul_nonneg S.ha.le (S.bn x)) (fun j hj => by
      have := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ j by omega) (show 0 ≤ S.v by omega)
      have hl : S.t+x-(j:ℤ)*S.v<S.t := by omega
      have hz : S.G (S.t+x-(j:ℤ)*S.v-S.r) = 0 := by
        rw [S.same _ (by omega), S.neg _ (by omega)]
      rw [V,hz,add_zero]
      exact S.lowEarly _ hl) h
  simpa [block] using he

private theorem lowOne {x : ℤ} (hx : x < S.v) (hp : 0 < S.V (S.t+x)) :
    S.V (S.t+x) = 1-S.a * S.b x := by
  have hh := (S.lowVal x hx).resolve_left
    (add_pos_of_pos_of_nonneg hp (mul_nonneg S.ha.le (S.bn _))).ne'
  linarith only [hh]

private theorem lowTwo (n : ℤ) :
    S.V n + S.V (n+S.v-(S.Q:ℤ)*S.v) ≤ 1 := by
  have hQ := S.hQ
  have p := block.two (r:=S.v) (L:=S.Q) (k:=S.Q-1) (by omega) (by omega) S.Vn n
  rw [Nat.cast_sub (by omega),Nat.cast_one,sub_mul,one_mul,
      show n-((S.Q:ℤ)*S.v-S.v)=n+S.v-(S.Q:ℤ)*S.v by omega] at p
  have h : block S.v S.Q S.V n + S.a*S.b (n-S.t) = 0 ∨
      block S.v S.Q S.V n + S.a*S.b (n-S.t) = 1 := S.flat n
  rcases h with h|h <;> linarith only [p,h,mul_nonneg S.ha.le (S.bn (n-S.t))]

private theorem lowUpper {n : ℤ} (hp : 0 < S.V n) :
    S.V (n+S.v) ≤ S.V (n+S.v-(S.Q:ℤ)*S.v) + S.a*S.b (n-S.t) := by
  have hc (j : ℤ) : block S.v S.Q S.V j + S.a*S.b (j-S.t) = 0 ∨
      block S.v S.Q S.V j + S.a*S.b (j-S.t) = 1 := S.flat j
  have h : 0 < block S.v S.Q S.V n := hp.trans_le
    (block.first (by have := S.hQ; omega) S.Vn _)
  have hf := (hc n).resolve_left
    (add_pos_of_pos_of_nonneg h (mul_nonneg S.ha.le (S.bn _))).ne'
  have e := block.diff S.v S.Q S.V (n+S.v)
  rw [add_sub_cancel_right] at e
  rcases hc (n+S.v) with h|h <;>
    linarith only [e,h,hf,mul_nonneg S.ha.le (S.bn (n+S.v-S.t))]

theorem lowFront :
    S.V S.r = 1 ∧ S.G S.r = 0 ∧ S.V (S.t+S.r) = 1 ∧ S.G (S.t+S.r) = S.a := by
  have ht := S.ht
  have hr := S.hr
  have hv := S.hv
  have h0 := S.b0
  have hr0 : S.V S.r = 1 := by
    have g := S.lowStep 0
    rw [zero_add,h0] at g
    exact le_antisymm (S.bound _) g
  have hr1 : S.G S.r = 0 := by
    have g := hr0
    rw [V,sub_self] at g
    linarith only [g,S.major 0,h0,S.Gn S.r]
  have hb : S.b S.r = 0 := by linarith only [hr1,S.major S.r,S.bn S.r]
  have h : S.G S.t = 1-S.a := by
    have f := S.lowVal 0 (by omega)
    rw [add_zero,V,S.same _ (by omega),S.same _ (by omega), S.neg (S.t-S.r) (by omega),
      h0,mul_one,add_zero] at f
    rw [S.same _ (by omega)]
    rcases f with f|f <;> linarith only [f,S.ha,S.bn S.t]
  have hg : 0 < S.V (S.t+S.r) := by
    have p := S.lowRear (S.t+S.r)
    rw [add_sub_cancel_right] at p
    linarith only [p,h,S.half]
  have hf := S.lowOne (by omega : S.r<S.v) hg
  rw [hb,mul_zero,sub_zero] at hf
  refine ⟨hr0,hr1,hf,?_⟩
  rw [V,add_sub_cancel_right,h] at hf
  linarith only [hf]

private theorem lowPrior (hb : S.G (S.t+2*S.r) = 1-S.a-S.a*S.b (2*S.r)) :
    S.V (S.t+3*S.r+S.v-(S.Q:ℤ)*S.v) = 0 := by
  let y := 3*S.r+S.v-(S.Q:ℤ)*S.v
  have hr := S.hr
  have ht := S.ht
  have hv := S.hv
  have hN := mul_le_mul_of_nonneg_right
    (show (2:ℤ) ≤ S.Q by exact_mod_cast S.hQ) (show 0 ≤ S.v by omega)
  have cap := S.lowTwo (3*S.r)
  have lo := S.lowStep (2*S.r)
  rw [show 2*S.r+S.r=3*S.r by omega] at lo
  have lim : S.b y + S.b (2*S.r) ≤ 1 := by
    unfold y
    linarith only [lo,cap,S.bV (3*S.r+S.v-(S.Q:ℤ)*S.v)]
  have h := S.lowTwo (S.t+3*S.r)
  rw [show S.t+3*S.r+S.v-(S.Q:ℤ)*S.v=S.t+y by unfold y; omega] at h ⊢
  have hp := S.lowRear (S.t+3*S.r)
  rw [show S.t+3*S.r-S.r=S.t+2*S.r by omega] at hp
  rcases S.lowVal y (by unfold y; omega) with k|k
  · linarith only [k,S.Vn (S.t+y),mul_nonneg S.ha.le (S.bn y)]
  · linarith only [k,h,hp,hb,S.half,mul_le_mul_of_nonneg_left lim S.ha.le]

private theorem lowContra (h2 : 0 < S.b (2*S.r))
    (h3 : S.V (S.t+S.r)=1)
    (hb : S.G (S.t+2*S.r) = 1-S.a-S.a*S.b (2*S.r)) : False := by
  have big : 1/2 < S.b (2*S.r) := by
    obtain ⟨_,hr0,_,_⟩ := S.lowFront
    have h := S.below (2*S.r) S.hv
    rw [V,show 2*S.r-S.r=S.r by omega,hr0,S.same _ le_rfl,add_zero] at h
    rcases h with h|h
    · linarith only [h,h2,mul_nonneg S.ha.le (S.bn (2*S.r-S.t))]
    · linarith only [h,S.half,mul_le_of_le_one_right S.ha.le (S.bb (2*S.r-S.t))]
  have pos : 0 < S.G (S.t+2*S.r) := by
    linarith only [hb,S.half,mul_le_of_le_one_right S.ha.le (S.bb (2*S.r))]
  have p2 := S.up (pos.trans_le (S.GV _))
  rw [add_sub_cancel_left,show S.t+2*S.r+S.v-S.t=2*S.r+S.v by omega] at p2
  have v3 := S.lowRear (S.t+3*S.r)
  rw [show S.t+3*S.r-S.r=S.t+2*S.r by omega] at v3
  have p3 := S.lowUpper (pos.trans_le v3)
  rw [S.lowPrior hb,zero_add,add_sub_cancel_left] at p3
  have hh : S.V (S.t+2*S.r+S.v) ≤ S.V (S.t+3*S.r+S.v) := by
    rw [V,show S.t+2*S.r+S.v-S.r=S.t+S.r+S.v by omega]
    have h := S.lowRear (S.t+3*S.r+S.v)
    rw [show S.t+3*S.r+S.v-S.r=S.t+2*S.r+S.v by omega] at h
    linarith only [h,h3,S.lowShift (S.t+S.r),S.GV (S.t+S.r+S.v)]
  have small := le_of_mul_le_mul_left (p2.trans (hh.trans p3)) S.ha
  have cap := S.lowShift (3*S.r)
  rw [V,V,show 3*S.r-S.r=2*S.r by omega,show 3*S.r+S.v-S.r=2*S.r+S.v by omega] at cap
  linarith only [big,small,cap,S.major (3*S.r),S.major (2*S.r),S.major (2*S.r+S.v),
    S.Gn (3*S.r+S.v)]

theorem low : S.b (2*S.r)=0 ∧ S.b (S.t+2*S.r)=1-S.a := by
  obtain ⟨_,_,h3,h4⟩ := S.lowFront
  have h := S.lowRear (S.t+2*S.r)
  rw [show S.t+2*S.r-S.r=S.t+S.r by omega,h4] at h
  have k := S.lowOne S.hv (S.ha.trans_le h)
  rw [V,show S.t+2*S.r-S.r=S.t+S.r by omega,h4] at k
  have hb : S.G (S.t+2*S.r) = 1-S.a-S.a*S.b (2*S.r) := by linarith only [k]
  have h0 := le_antisymm (not_lt.mp fun hp => S.lowContra hp h3 hb) (S.bn _)
  rw [h0,mul_zero,sub_zero] at hb
  rw [S.peel _ le_rfl (by linarith only [hb,S.ha])] at hb
  exact ⟨h0,hb⟩

private theorem lowMarker {x : ℤ} (hx : x < S.t) (hb : S.b x = 1) :
    S.G (S.t+x+S.v-S.r) = S.a := by
  have ht := S.ht
  have hr := S.hr
  have hv := S.hv
  have h := S.lowVal x (by omega)
  rw [hb,mul_one] at h
  have h1 : S.V (S.t+x) = 1-S.a := by
    rcases h with h|h <;> linarith only [h,S.Vn (S.t+x),S.ha]
  have h2 : S.G (S.t+x) = 1-S.a := by
    rw [V] at h1
    rcases S.lowEarly (S.t+x-S.r) (by omega) with k|k <;>
      linarith only [k,h1,S.Gn (S.t+x),S.ha]
  have h3 : S.b (x+S.r) = 0 := by
    have p := S.bound (x+S.r)
    rw [V,add_sub_cancel_right] at p
    linarith only [p,S.major (x+S.r),S.major x,hb,S.bn (x+S.r)]
  have h4 : S.V (S.t+(x+S.r)) = 1 := by
    have p := S.lowRear (S.t+(x+S.r))
    rw [← add_assoc,add_sub_cancel_right,add_assoc] at p
    rw [S.lowOne (by omega : x+S.r < S.v)
      (by linarith only [p,h2,S.half]),h3,mul_zero,sub_zero]
  have h5 : S.b (x+S.v)=0 := by
    linarith only [S.lowShift x,S.bV x,S.bV (x+S.v),hb,S.bn (x+S.v)]
  have up := S.up (show 0 < S.V (S.t+x) by linarith only [h1,S.half])
  rw [add_sub_cancel_left,show S.t+x+S.v-S.t=x+S.v by omega,hb,h5,sub_zero,mul_one] at up
  have p := S.lowShift (S.t+(x+S.r))
  have q := S.lowRear (S.t+(x+S.r)+S.v)
  rw [show S.t+(x+S.r)+S.v-S.r=S.t+x+S.v by omega] at q
  have r := S.lowShift (S.t+x)
  rw [show S.V (S.t+x+S.v) = S.G (S.t+x+S.v) + S.G (S.t+x+S.v-S.r) by rfl] at r up
  linarith only [up,h1,r,p,q,h4,S.Gn (S.t+x+S.v)]

private theorem lowLanding {y : ℤ} (hy : y < S.t)
    (he : S.G (S.t+(y+S.r)) = S.a) : S.b y ≠ 0 := by
  intro hz
  have := S.ht
  have := S.hr
  have := S.hv
  have u := S.lowOne (by omega : y+S.r < S.v)
    (show 0 < S.V (S.t+(y+S.r)) by linarith only [S.GV (S.t+(y+S.r)),he,S.ha])
  rw [V,show S.t+(y+S.r)-S.r=S.t+y by omega,he] at u
  have h0 : 0 < S.G (S.t+y) := by
    linarith only [u,S.half,mul_le_of_le_one_right S.ha.le (S.bb (y+S.r))]
  have h1 := S.lowOne (by omega : y < S.v) (h0.trans_le (S.GV _))
  rw [V,hz,mul_zero,sub_zero] at h1
  rcases S.lowEarly (S.t+y-S.r) (by omega) with h|h <;>
    linarith only [h,u,h1,h0,S.ha,mul_nonneg S.ha.le (S.bn (y+S.r))]

theorem wrap (h : 0 < S.b (2*S.t+2*S.r)) : S.b (2*S.t+3*S.r-2*S.v)=0 := by
  have := S.ht
  have := S.hr
  have := S.hv
  let x := 2*S.t+3*S.r-2*S.v
  let y := 2*S.t+S.r-S.v
  apply (S.early x (by unfold x; omega)).resolve_right
  intro hb
  have he := S.lowMarker (x:=x) (by unfold x; omega) hb
  rw [show S.t+x+S.v-S.r=S.t+(y+S.r) by unfold x y; omega] at he
  have hy : y < S.t := by unfold y; omega
  have h1 := (S.early y hy).resolve_left (S.lowLanding hy he)
  have h2 := S.lowStep y
  rw [show y+S.r=2*S.t+2*S.r-S.v by unfold y; omega] at h2
  linarith only [h,h1,h2,S.pair (2*S.t+2*S.r),S.bV (2*S.t+2*S.r)]

end Letac.Short
