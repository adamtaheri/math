module
public import Letac.Pulse

/-! A selected progression of length at least three cannot have its first
positive return at a multiple of its stride before the light position.
The proof compares its windows with a second, larger progression. -/
@[expose] public section
noncomputable section
namespace Letac.Strip
open Finset

variable (S : Strip)
abbrev N := (S.e.len:ℤ)*S.v
def F (x : ℤ) := block S.v S.e.len S.w (S.D.t+x)
def T (x : ℤ) := block S.v S.e.len S.W (S.D.t+x)
def C (x : ℤ) := S.T x + S.D.a*S.D.b x

theorem Fn (x : ℤ) : 0 ≤ S.F x := by unfold F block; exact sum_nonneg fun j _ => S.wn _
theorem wF (x : ℤ) : S.w (S.D.t+x) ≤ S.F x :=
  block.first (by have := S.e.hlen; omega) S.wn _
theorem WT (x : ℤ) : S.W (S.D.t+x) ≤ S.T x :=
  block.first (by have := S.e.hlen; omega) S.Wn _
theorem cbin (x : ℤ) : S.C x = 0 ∨ S.C x = 1 := by
  have h := S.flat (S.D.t+x)
  rw [add_sub_cancel_left] at h
  exact h
theorem swap (x : ℤ) : block S.r S.d.len S.F x = S.T x := by
  unfold T F W block
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  congr 1
  omega

theorem vdiff (x : ℤ) :
    S.W (S.D.t+x) - S.W (S.D.t+(x-S.N)) =
      S.C x - S.C (x-S.v) - S.D.a*S.D.b x + S.D.a*S.D.b (x-S.v) := by
  have hh := block.diff S.v S.e.len S.W (S.D.t+x)
  rw [add_sub_assoc,add_sub_assoc] at hh
  unfold C T
  unfold N
  linarith only [hh]

theorem prev_binary {x : ℤ} (hx : x < S.N)
    (h0 : S.D.b x = 0) (h1 : S.D.b (x-S.v) = 0) :
    S.W (S.D.t+x) = 0 ∨ S.W (S.D.t+x) = 1 := by
  have h := S.vdiff x
  rw [h0,h1,mul_zero] at h
  have hl := S.Wn (S.D.t+x)
  have hu := S.bound (S.D.t+x)
  have hb := S.Wbinary (show S.D.t+(x-S.N) < S.D.t by omega)
  rcases S.cbin x with h2|h2 <;> rcases S.cbin (x-S.v) with h3|h3 <;>
    rcases hb with h4|h4 <;> first | left; linarith only [h,h2,h3,h4,hl,hu] | right; linarith only [h,h2,h3,h4,hl,hu]

theorem flux_binary {x : ℤ} (hx : x < S.N + S.v)
    (h0 : S.D.b (x+S.v) = 0) (h1 : S.D.b x = 0)
    (h2 : S.D.b (x+S.v-S.N) = 0) (h3 : S.D.b (x-S.N) = 0) :
    S.W (S.D.t+(x+S.v)) = 0 ∨ S.W (S.D.t+(x+S.v)) = 1 := by
  have h := S.vdiff (x+S.v)
  rw [add_sub_cancel_right,h0,h1,mul_zero] at h
  have hl := S.Wn (S.D.t+(x+S.v))
  have hu := S.bound (S.D.t+(x+S.v))
  have hb : S.W (S.D.t+(x+S.v-S.N)) = 0 ∨ S.W (S.D.t+(x+S.v-S.N)) = 1 := by
    rcases (S.Wn (S.D.t+(x+S.v-S.N))).eq_or_lt with he|he
    · exact Or.inl he.symm
    · exact Or.inr (S.full (by omega) h2 (by rwa [show x+S.v-S.N-S.v = x-S.N by omega]) he)
  rcases S.cbin (x+S.v) with hc|hc <;> rcases S.cbin x with h4|h4 <;>
    rcases hb with h5|h5 <;>
      first | left; linarith only [h,hc,h4,h5,hl,hu] | right; linarith only [h,hc,h4,h5,hl,hu]

theorem empty_flux {x u : ℤ} (hx : x + u < S.N + S.v)
    (hleft : S.W (S.D.t+(x-S.r)) = 1) (hupper : 0 < S.W (S.D.t+(x+S.v)))
    (h0 : S.D.b (x+S.v+u) = 0) (h1 : S.D.b (x+u) = 0)
    (h2 : S.D.b (x+S.v+u-S.N) = 0) (h3 : S.D.b (x+u-S.N) = 0)
    (hu : ∀ n, S.w (n-u) ≤ S.W n) : S.W (S.D.t+(x+u)) = 0 := by
  have h := S.pair (S.D.t+(x+S.v)-S.r)
  rw [show S.D.t+(x+S.v)-S.r-S.v = S.D.t+(x-S.r) by omega,hleft] at h
  have hp : 0 < S.w (S.D.t+(x+S.v)) := by
    linarith only [h,hupper,S.diff (S.D.t+(x+S.v)),S.wn (S.D.t+(x+S.v)-S.width)]
  have hu' := hu (S.D.t+(x+u+S.v))
  rw [show S.D.t+(x+u+S.v)-u = S.D.t+(x+S.v) by omega] at hu'
  have he := S.flux_binary hx (by rw [add_right_comm x u]; exact h0)
    h1 (by rw [add_right_comm x u]; exact h2) h3
  have hp' := he.resolve_left (ne_of_gt (hp.trans_le hu'))
  have hh := S.pair (S.D.t+(x+u+S.v))
  rw [hp',← add_assoc S.D.t,add_sub_cancel_right] at hh
  linarith only [hh,S.Wn (S.D.t+(x+u))]

theorem pair_values {x : ℤ} (hx : x < S.N) (hb : 0 < S.D.b x)
    (h0 : S.D.b (x-S.v) = 0) (h1 : S.D.b (x+S.v) = 0)
    (h2 : S.D.b (x+S.v-S.N) = 0) :
    S.T x = 1 - S.D.a*S.D.b x ∧ S.W (S.D.t+x) = S.T x ∧
    0 < S.W (S.D.t+(x+S.v)) := by
  have hv : 2*S.v ≤ S.N := mul_le_mul_of_nonneg_right
    (show (2:ℤ) ≤ S.e.len by exact_mod_cast S.e.hlen) S.e.hstride.le
  have hv' : 0 < S.v := S.e.hstride
  have hp := mul_pos S.D.ha hb
  have hlt := lt_of_le_of_lt (mul_le_of_le_one_right S.D.ha.le (S.D.bound x)) S.D.small
  have hc : S.C x = 1 := (S.cbin x).resolve_left (by
    unfold C
    linarith only [hp,S.WT x,S.Wn (S.D.t+x)])
  have ht : S.T x = 1-S.D.a*S.D.b x := by unfold C at hc; linarith
  refine ⟨ht,?_,?_⟩
  · have h := S.vdiff x
    rw [hc,h0,mul_zero] at h
    have hle := S.WT x
    have hn := S.Wn (S.D.t+x)
    have hb' := S.Wbinary (show S.D.t+(x-S.N) < S.D.t by omega)
    rcases S.cbin (x-S.v) with h3|h3 <;> rcases hb' with h4|h4 <;>
      linarith only [h,h3,h4,hp,hle,hn,ht]
  · have h := S.vdiff (x+S.v)
    rw [add_sub_cancel_right,hc,h1,mul_zero] at h
    have hb' := S.prev_binary (by omega) h2 (S.D.neg _ (by omega))
    rcases S.cbin (x+S.v) with h3|h3 <;> rcases hb' with h4|h4 <;>
      linarith only [h,h3,h4,hp,hlt,S.Wn (S.D.t+(x+S.v))]

theorem visible {x : ℤ} (hx : S.W (S.D.t+x) = S.T x)
    (u : ℤ) (hu : ∀ n, S.w (n-u) ≤ S.W n) : S.F (x-u) = S.w (S.D.t+x-u) := by
  have he : ∑ k ∈ range S.e.len, (S.W (S.D.t+x-(k:ℤ)*S.v) -
      S.w (S.D.t+x-(k:ℤ)*S.v-u)) = S.T x - S.F (x-u) := by
    rw [sum_sub_distrib]
    unfold T F block
    congr 1
    refine sum_congr rfl fun k _ => ?_
    congr 1; omega
  have hle := single_le_sum (f := fun k : ℕ => S.W (S.D.t+x-(k:ℤ)*S.v) -
      S.w (S.D.t+x-(k:ℤ)*S.v-u)) (fun k _ => sub_nonneg.mpr (hu _))
      (show 0 ∈ range S.e.len by have := S.e.hlen; simp; omega)
  rw [he,Nat.cast_zero,zero_mul,sub_zero,hx] at hle
  have hge := S.wF (x-u)
  rw [← add_sub_assoc] at hge
  linarith only [hle,hge]

def Clear (x : ℤ) : Prop :=
  S.D.b (x-S.v) = 0 ∧ S.D.b (x+S.v) = 0 ∧ S.D.b (x+S.v-S.N) = 0 ∧
  S.D.b (x-S.r) = 0 ∧ S.D.b (x-S.r-S.v) = 0 ∧
  ∀ u : ℤ, (u = 2*S.r ∨ (u = S.r ∧ S.D.b x = 1)) →
    S.D.b (x+S.v+u) = 0 ∧ S.D.b (x+u) = 0 ∧ S.D.b (x+S.v+u-S.N) = 0

theorem no_return_tail (hL : 3 ≤ S.d.len) {x : ℤ}
    (ht : S.T x - S.F x = S.D.a ∨
    (S.T x - S.F x = 1-S.D.a ∧ 0 < S.F (x-S.r)) ∨ S.T x - S.F x = 1)
    (hx : x < S.N) (hc : S.Clear x)
    (hm : S.D.b x = 1 ∨ S.D.b x = 1-S.D.a)
    {u : ℤ} (hu : u = S.r ∨ u = 2*S.r) (hfull : S.D.b x = 1 → u = S.r)
    (hempty : S.W (S.D.t+(x-S.r)) = 1 → 0 < S.W (S.D.t+(x+S.v)) →
              (∀ n, S.w (n-u) ≤ S.W n) → S.W (S.D.t+(x+u)) = 0) : False := by
  have hr := S.hr
  have hb : 0 < S.D.b x := by rcases hm with h|h <;> linarith [S.D.small]
  obtain ⟨ha,hv,hN,hr0,hrv,_⟩ := hc
  obtain ⟨hval,hw,hup⟩ := S.pair_values (x := x) (by omega) hb ha hv hN
  have hp : 0 < S.T x - S.F x := by
    rcases ht with h|⟨h,_⟩|h <;> linarith only [h,S.D.ha,S.D.small]
  have hleft : S.W (S.D.t+(x-S.r)) = 1 := by
    apply (S.prev_binary (x := x-S.r) (by omega) hr0 hrv).resolve_left
    intro he
    rw [← add_sub_assoc] at he
    linarith only [hw,hp,he,S.diff (S.D.t+x),S.wF x,S.wn (S.D.t+x-S.width)]
  have hu2 (n : ℤ) : S.w (n-2*S.r) ≤ S.W n := by
    have h := block.two (r := S.r) (L := S.d.len) (k := 2) hL (by decide) S.wn n
    rw [Nat.cast_ofNat] at h
    exact le_trans (le_add_of_nonneg_left (S.wn n)) h
  have hu1 (n : ℤ) : S.w (n-S.r) ≤ S.W n :=
    le_trans (le_add_of_nonneg_left (S.wn n)) (S.next n)
  have hu' : ∀ n, S.w (n-u) ≤ S.W n := by
    rcases hu with rfl|rfl
    · exact hu1
    · exact hu2
  have he := hempty hleft hup hu'
  have hF : S.F x = 0 := by
    have hf := S.visible hw 0 (by simpa using S.wW)
    simp only [sub_zero] at hf
    have h := hu' (S.D.t+(x+u))
    rw [show S.D.t+(x+u)-u = S.D.t+x by omega,he] at h
    linarith only [hf,h,S.Fn x]
  rw [hF,sub_zero] at ht
  rcases hm with hunit|hsmall
  · have he' := he
    rw [hfull hunit] at he'
    have hf := S.visible hw S.r hu1
    have h := hu2 (S.D.t+(x+S.r))
    rw [show S.D.t+(x+S.r)-2*S.r = S.D.t+x-S.r by omega,he'] at h
    have hhalf := S.D.no_reciprocal 2 (by decide)
    norm_num at hhalf
    rw [hunit,mul_one] at hval
    rcases ht with hs|⟨_,hs⟩|hs
    · exact hhalf (by linarith only [hval,hs])
    · linarith only [h,hf,hs]
    · linarith only [hs,hval,S.D.ha]
  · rw [hsmall] at hval
    rcases ht with hs|⟨hs,_⟩|hs <;>
      nlinarith only [hval,hs,S.D.ha,S.D.small,sq_pos_of_pos S.D.ha,
        sq_pos_of_pos (sub_pos.mpr S.D.small),mul_pos S.D.ha (sub_pos.mpr S.D.small)]

theorem no_return_core (hL : 3 ≤ S.d.len) {k : ℕ} (hk : 0 < k)
    (hbin : ∀ j : ℕ, 0 < j → j < k → S.D.b ((j:ℤ)*S.r) = 0)
    (hx : (k:ℤ)*S.r < S.N) (hc : S.Clear ((k:ℤ)*S.r))
    (hm : S.D.b ((k:ℤ)*S.r) = 1 ∨ S.D.b ((k:ℤ)*S.r) = 1-S.D.a)
    {u : ℤ} (hu : u = S.r ∨ u = 2*S.r) (hfull : S.D.b ((k:ℤ)*S.r) = 1 → u = S.r)
    (hempty : let x := (k:ℤ)*S.r
              S.W (S.D.t+(x-S.r)) = 1 → 0 < S.W (S.D.t+(x+S.v)) →
              (∀ n, S.w (n-u) ≤ S.W n) → S.W (S.D.t+(x+u)) = 0) : False := by
  let x := (k:ℤ)*S.r
  change x < S.N at hx
  change S.D.b x = 1 ∨ S.D.b x = 1-S.D.a at hm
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
  apply S.no_return_tail hL ht hx hc hm hu hfull
  exact hempty

theorem no_return_far (hL : 3 ≤ S.d.len) {k : ℕ} (hk : 0 < k)
    (hbin : ∀ j : ℕ, 0 < j → j < k → S.D.b ((j:ℤ)*S.r) = 0)
    (hx : (k:ℤ)*S.r < S.N) (hc : S.Clear ((k:ℤ)*S.r))
    (hm : S.D.b ((k:ℤ)*S.r) = 1 ∨ S.D.b ((k:ℤ)*S.r) = 1-S.D.a)
    (hstep : S.D.b ((k:ℤ)*S.r) = 1 → (k:ℤ)*S.r + S.r < S.N)
    (hwrap : S.D.b ((k:ℤ)*S.r) ≠ 1 → S.D.b ((k:ℤ)*S.r+2*S.r-S.N) = 0) : False := by
  let x := (k:ℤ)*S.r
  change x < S.N at hx
  change S.D.b x = 1 ∨ S.D.b x = 1-S.D.a at hm
  have hrest := hc.2.2.2.2.2
  have hr := S.hr
  have hv : 2*S.r < S.v := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ S.d.len by omega) hr.le) S.hv
  by_cases h : S.D.b x = 1
  · apply S.no_return_core hL hk hbin (by omega) hc hm (Or.inl rfl) (fun _ => rfl)
    intro _ hleft hup hu
    obtain ⟨h0,h1,h2⟩ := hrest S.r (Or.inr ⟨rfl,h⟩)
    have h' : x + S.r < S.N := hstep h
    exact S.empty_flux (x := x) (u := S.r) (by omega) hleft hup h0 h1 h2
      (S.D.neg _ (by omega)) hu
  · apply S.no_return_core hL hk hbin (by omega) hc hm (Or.inr rfl) (fun h' => (h h').elim)
    intro _ hleft hup hu
    obtain ⟨h0,h1,h2⟩ := hrest (2*S.r) (Or.inl rfl)
    exact S.empty_flux (x := x) (u := 2*S.r) (by omega) hleft hup h0 h1 h2 (hwrap h) hu

theorem no_return (hL : 3 ≤ S.d.len) {k : ℕ} (hk : 0 < k)
    (hbin : ∀ j : ℕ, 0 < j → j < k → S.D.b ((j:ℤ)*S.r) = 0)
    (hx : (k:ℤ)*S.r + 2*S.r < S.N) (hc : S.Clear ((k:ℤ)*S.r))
    (hm : S.D.b ((k:ℤ)*S.r) = 1 ∨ S.D.b ((k:ℤ)*S.r) = 1-S.D.a) : False := by
  let x := (k:ℤ)*S.r
  change x+2*S.r < S.N at hx
  change S.D.b x = 1 ∨ S.D.b x = 1-S.D.a at hm
  have hr := S.hr
  apply S.no_return_far hL hk hbin (by unfold x at hx; omega) hc hm
  · intro _; unfold x at hx; omega
  · intro _; exact S.D.neg _ (by unfold x at hx; omega)

end Letac.Strip
