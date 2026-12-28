module
public import Letac.Modular
public import Letac.GapAdvance
public import Letac.Quadratic
import Letac.Energy
import Letac.Early
import Letac.Pairing

/-!
The second translate for a first digit of length at least three.
We first extend the quadratic energy obstruction to arbitrary monic
quadratic relations. This forces a positive diagonal at the second
translate, making the two-step comparison with the outer digit exact.
-/
public section
noncomputable section
namespace Letac.One
open Finset Polynomial

variable (D : One)

private theorem mul_affine {a x : ℝ} (hx : Quadratic a x) (he : Quadratic a (a^2)) :
    Quadratic a (a*x) := by
  obtain ⟨c,d,rfl⟩ := hx
  obtain ⟨p,q,h⟩ := he
  refine ⟨d*p,c+d*q,?_⟩
  push_cast
  linarith only [congrArg (fun z : ℝ => z * d) h]

/-- Below twice the light position the recurrence is affine in a.
Under a monic quadratic relation it remains affine everywhere. -/
private theorem affine_until (j : ℤ) (h : j < 2*D.t ∨ Quadratic D.a (D.a^2)) :
    Quadratic D.a (D.b j) := by
  suffices ∀ n : ℕ, ∀ k : ℤ, k < n → (k < 2*D.t ∨ Quadratic D.a (D.a^2)) →
      Quadratic D.a (D.b k) from this (j.toNat+1) j (by omega) h
  intro n
  induction n with
  | zero =>
    intro k hk _
    rw [D.neg k (by omega)]
    exact Quadratic.zero
  | succ n ih =>
    intro k hk hb
    have hr := D.hr
    have ht := D.ht
    have hm : Quadratic D.a (D.mass k) := by
      have h : D.mass k = 0 ∨ D.mass k = 1 := D.flat k
      rcases h with h | h
      · rw [h]; exact Quadratic.zero
      · rw [h]; exact Quadratic.one
    have hs : Quadratic D.a (∑ i ∈ (range (D.p+1)).erase 0, D.b (k-D.u i)) := by
      apply Quadratic.sum
      intro i hi
      obtain ⟨hi0,hip⟩ := mem_erase.mp hi
      have hu := D.ub (Nat.le_of_lt_succ (mem_range.mp hip)) (Nat.pos_of_ne_zero hi0)
      exact ih _ (by omega) (hb.imp_left (by omega))
    have hl : Quadratic D.a (D.a*D.b (k-D.t)) := by
      rcases hb with hb|hb
      · rcases D.binary (show k-D.t < D.t by omega) with h|h
        · rw [h,mul_zero]; exact Quadratic.zero
        · exact ⟨0,1,by simp [h]⟩
      · exact mul_affine (ih (k-D.t) (by omega) (.inr hb)) hb
    have he := (hm.sub hl).sub hs
    rw [mass, add_sub_cancel_right, ← add_sum_erase _ _ (show 0 ∈ range (D.p+1) by simp),
      add_sub_cancel_right, D.u0, sub_zero] at he
    exact he

namespace MonicTwo

variable {a : ℝ} {p q : ℤ}

/-- Multiplying a relation by the other root replaces its second
coefficient by minus the first, strictly decreasing the absolute value. -/
private theorem independent (ha : 0 < a) (hs : a < 1)
    (he : a^2 = (p:ℝ) + q*a) (c d : ℤ) (h : (c : ℝ) + d * a = 0) : c = 0 ∧ d = 0 := by
  suffices ∀ n : ℕ, ∀ u v : ℤ, |v| ≤ n → (u : ℝ) + v * a = 0 → u = 0 ∧ v = 0 from
    this d.natAbs c d (by rw [Int.natCast_natAbs]) h
  intro n
  induction n with
  | zero =>
    intro u v hv huv
    have hv0 : v = 0 := abs_eq_zero.mp (le_antisymm (by simpa using hv) (abs_nonneg _))
    simp [hv0] at huv
    exact ⟨huv,hv0⟩
  | succ n ih =>
    intro u v hv huv
    by_cases hv0 : v = 0
    · simp [hv0] at huv
      exact ⟨huv,hv0⟩
    have hlt : |(u : ℝ)| < |(v : ℝ)| := by
      rw [show (u : ℝ) = -(v * a) by linarith, abs_neg, abs_mul, abs_of_pos ha]
      exact mul_lt_of_lt_one_right (abs_pos.mpr (by exact_mod_cast hv0)) hs
    have hlt' : |u| < |v| := by exact_mod_cast hlt
    have hnext : ((q*u-v*p : ℤ) : ℝ) + ((-u : ℤ) : ℝ) * a = 0 := by
      push_cast
      linarith only [congrArg (fun x : ℝ => x * (q-a)) huv,
        congrArg (fun x : ℝ => x * v) he]
    obtain ⟨_,hu'⟩ := ih (q*u-v*p) (-u) (by rw [abs_neg]; omega) hnext
    have hu : u = 0 := by omega
    simp [hu,hv0,ha.ne'] at huv

private theorem disc (ha : 0 < a) (hs : a < 1) (he : a^2 = (p:ℝ) + q*a) :
    4 ≤ q^2+4*p := by
  by_cases hq : q ≤ 0
  · have ht : (0:ℝ) < p := by
      linarith [mul_nonpos_of_nonpos_of_nonneg (show (q:ℝ) ≤ 0 by exact_mod_cast hq) ha.le,
        sq_pos_of_pos ha]
    have ht' : 0 < p := by exact_mod_cast ht
    have := sq_nonneg q
    omega
  have hlo : (p:ℝ) < 0 := by
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    nlinarith
  have hlo' : p < 0 := by exact_mod_cast hlo
  have hq2 : 2 ≤ q := by
    have : (0:ℝ) < p+q := by nlinarith [show (1:ℝ) ≤ q by exact_mod_cast (show 1 ≤ q by omega)]
    have : 0 < p+q := by exact_mod_cast this
    omega
  have ht : (1:ℝ) < p+q := by
    nlinarith [show (2:ℝ) ≤ q by exact_mod_cast hq2]
  have ht' : 1 < p+q := by exact_mod_cast ht
  nlinarith [sq_nonneg (q-2)]

private def constantPart (p c d : ℤ) := c^2 + p*d^2 - c
private def linearPart (q c d : ℤ) := 2*c*d + q*d^2 - d
private def tr (p q c d : ℤ) := 2 * constantPart p c d + q * linearPart q c d

private theorem trace_bound (hdc : 4 ≤ q^2+4*p) (c d : ℤ) :
    0 ≤ tr p q c d ∧ (tr p q c d = 0 → d = 0 ∧ (c = 0 ∨ c = 1)) := by
  by_cases hd : d = 0
  · subst d
    have hx : 0 ≤ c * (c-1) := by
      rcases le_or_gt c 0 with hc | hc
      · exact mul_nonneg_of_nonpos_of_nonpos hc (by omega)
      · exact mul_nonneg hc.le (by omega)
    have h : tr p q c 0 = 2 * (c * (c-1)) := by
      unfold tr constantPart linearPart
      ring
    rw [h]
    refine ⟨by omega, fun hz => ⟨rfl,?_⟩⟩
    have hz' : c * (c-1) = 0 := by omega
    exact (mul_eq_zero.mp hz').imp_right sub_eq_zero.mp
  · have hp : 0 < d^2 := sq_pos_of_ne_zero hd
    have hx := sq_nonneg (2*c+q*d-1)
    have h : 2 * tr p q c d = (2*c+q*d-1)^2 + (q^2+4*p)*d^2 - 1 := by
      unfold tr constantPart linearPart
      ring
    have := mul_le_mul_of_nonneg_right hdc hp.le
    omega

private theorem binary {ι : Type} (s : Finset ι) (f : ι → ℝ) (ha : 0 < a)
    (hs : a < 1) (he : a^2 = (p:ℝ) + q*a) (hf : ∀ i ∈ s, Quadratic a (f i))
    (hen : ∑ i ∈ s, (f i ^ 2 - f i) = 0) : ∀ i ∈ s, f i = 0 ∨ f i = 1 := by
  unfold Quadratic at hf
  choose! c d hcd using hf
  have hsum : ((∑ i ∈ s, constantPart p (c i) (d i) : ℤ) : ℝ) +
      ((∑ i ∈ s, linearPart q (c i) (d i) : ℤ) : ℝ) * a = 0 := by
    rw [Int.cast_sum, Int.cast_sum, Finset.sum_mul, ← sum_add_distrib, ← hen]
    apply sum_congr rfl
    intro i hi
    rw [hcd i hi]
    unfold constantPart linearPart
    push_cast
    linarith only [congrArg (fun x : ℝ => x * (d i : ℝ)^2) he]
  obtain ⟨hc,hd⟩ := independent ha hs he _ _ hsum
  have htr : ∑ i ∈ s, tr p q (c i) (d i) = 0 := by
    unfold tr
    rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc, hd]
    simp
  intro i hi
  have ht := trace_bound (disc ha hs he)
  have hz := (sum_eq_zero_iff_of_nonneg (fun k _ => (ht (c k) (d k)).1)).mp htr i hi
  obtain ⟨hd0,hc0⟩ := (ht _ _).2 hz
  rcases hc0 with h | h <;> simp [hcd i hi, h, hd0]

end MonicTwo

/-- The conjugate trace of the difference energy excludes every monic quadratic. -/
theorem square_not_affine : ¬ Quadratic D.a (D.a^2) := by
  intro he
  obtain ⟨S,h0,hen⟩ := D.energy
  have hb (n : ℤ) := D.affine_until n (.inr he)
  have hq (n : ℤ) : Quadratic D.a (D.diff n) := by
    unfold diff
    exact Quadratic.add (Quadratic.sum fun _ _ => hb _) (mul_affine (hb _) he)
  obtain ⟨p,q,h⟩ := he
  have hz := MonicTwo.binary S D.diff D.ha D.small h (fun i _ => hq i) hen 0 h0
  have hunit : 1 ≤ ∑ i ∈ range (D.p+1), D.b (D.u i) := by
    simpa [D.u0, D.b0] using single_le_sum (f := fun i => D.b (D.u i))
      (fun _ _ => D.bn _) (show 0 ∈ range (D.p+1) by simp)
  have ht : D.b D.t = 1-D.a := by simpa using D.low_unit D.hr D.b0
  have hgt : 1 < D.diff 0 := by
    simp only [diff, sub_zero, ht]
    exact lt_add_of_le_of_pos hunit (mul_pos D.ha (sub_pos.mpr D.small))
  rcases hz with h | h <;> linarith

/-- The light contribution at twice the light position cannot be cancelled
by affine terms alone. -/
theorem second_positive : 0 < D.b (D.t+D.t) := by
  by_contra! h
  have hz := le_antisymm h (D.bn _)
  have hq : Quadratic D.a (∑ i ∈ range (D.p+1), D.b (D.t+D.t-D.u i)) := by
    apply Quadratic.sum
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl|hip
    · rw [D.u0,sub_zero,hz]
      exact Quadratic.zero
    · have := D.ub (Nat.le_of_lt_succ (mem_range.mp hi)) hip
      have := D.hr
      exact D.affine_until _ (.inl (by omega))
  have hm : Quadratic D.a (D.mass (D.t+D.t)) := by
    have h : D.mass (D.t+D.t) = 0 ∨ D.mass (D.t+D.t) = 1 := D.flat _
    rcases h with h | h
    · rw [h]; exact Quadratic.zero
    · rw [h]; exact Quadratic.one
  have ha : Quadratic D.a D.a := ⟨0,1,by simp⟩
  apply D.square_not_affine
  have hs := ha.sub (hm.sub hq)
  have ht : D.b D.t = 1-D.a := by simpa using D.low_unit D.hr D.b0
  rw [mass,add_sub_cancel_left,add_sub_cancel_right,ht] at hs
  rwa [show D.a - D.a*(1-D.a) = D.a^2 by ring] at hs

end Letac.One

namespace Letac.Strip

/-- A full lower window to the left of the second translate would wipe
out the window two steps to its right, contradicting the positive diagonal. -/
private theorem first_half_core (S : Strip) (hl : 3 ≤ S.d.len) (hr : S.r = S.D.r)
    (ht : S.D.t < S.N) (hc : S.Clear S.D.t)
    (hz : S.D.b (S.D.t+2*S.r-S.N) = 0) : S.D.a < 1/2 := by
  have hb : S.D.b S.D.t = 1-S.D.a := by simpa using S.D.low_unit S.D.hr S.D.b0
  have hb' : 0 < S.D.b S.D.t := by rw [hb]; exact sub_pos.mpr S.D.small
  have hv : 2*S.r < S.v :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ S.d.len by omega) S.hr.le) S.hv
  have hrp := S.hr
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hc
  obtain ⟨hval,hw,hup⟩ := S.pair_values ht hb' h0 h1 h2
  have hu (n : ℤ) : S.w (n-2*S.r) ≤ S.W n := by
    have h := block.two (r := S.r) (L := S.d.len) (k := 2) hl (by decide) S.wn n
    rw [Nat.cast_ofNat] at h
    exact le_trans (le_add_of_nonneg_left (S.wn n)) h
  have hleft : S.W (S.D.t+(S.D.t-S.r)) = 0 := by
    apply (S.prev_binary (x := S.D.t-S.r) (by omega) h3 h4).resolve_right
    intro h
    obtain ⟨hp,hq,hj⟩ := h5 (2*S.r) (.inl rfl)
    have hz' := S.empty_flux (x := S.D.t) (u := 2*S.r) (by omega) h hup hp hq hj hz hu
    have hd := hu (S.D.t+(S.D.t+2*S.r))
    rw [hz',show S.D.t+(S.D.t+2*S.r)-2*S.r = S.D.t+S.D.t by omega] at hd
    exact (S.D.second_positive.trans_le ((S.major _).trans hd)).false
  rw [← add_sub_assoc] at hleft
  have hh : S.T S.D.t ≤ S.w (S.D.t+S.D.t) := by
    linarith only [hw,hleft,S.diff (S.D.t+S.D.t),S.wn (S.D.t+S.D.t-S.width)]
  have hn := S.next (S.D.t+(S.D.t+S.r))
  rw [show S.D.t+(S.D.t+S.r)-S.r=S.D.t+S.D.t by omega] at hn
  have hu' : S.T S.D.t ≤ S.T (S.D.t+S.r) := by
    exact hh.trans ((le_trans (le_add_of_nonneg_left (S.wn _)) hn).trans (S.WT _))
  have hi : S.C (S.D.t+S.r) ≤ 1 := by
    rcases S.cbin (S.D.t+S.r) with h|h <;> linarith only [h]
  unfold C at hi
  rw [show S.D.b (S.D.t+S.r) = S.D.a by rw [hr,S.D.first_gap_mass]] at hi
  rw [hb] at hval
  have he : S.D.a * 2 ≠ 1 := by simpa using S.D.no_reciprocal 2 (by decide)
  by_contra! h
  have hg : 1 < S.D.a * 2 := lt_of_le_of_ne (by linarith only [h]) (Ne.symm he)
  nlinarith only [hi,hu',hval,mul_pos S.D.ha (sub_pos.mpr hg)]

end Letac.Strip

namespace Letac.One
open Finset Polynomial

private def point (z : ℤ) : ℝ := if z = 0 then 1 else 0

private theorem peel_point {d : Digit} {ds : List Digit} {z : ℤ}
    (h : spread (d::ds) point z ≠ 0) :
    ∃ y : ℤ, z+d.stride ≤ y+(d.len:ℤ)*d.stride ∧ spread ds point y ≠ 0 := by
  rw [spread_cons,block] at h
  obtain ⟨i,hi,hne⟩ := exists_ne_zero_of_sum_ne_zero h
  have := mem_range.mp hi
  have hm := mul_le_mul_of_nonneg_right (show (i:ℤ)+1 ≤ d.len by omega) d.hstride.le
  rw [add_mul,one_mul] at hm
  exact ⟨_,by omega,hne⟩

private theorem outer_point {d : Digit} {ds : List Digit} {z : ℤ}
    (hc : (d::ds).IsChain separated) (h : spread (d::ds) point z ≠ 0) :
    ∃ e ∈ d::ds, d.stride ≤ e.stride ∧ z+d.stride ≤ (e.len:ℤ)*e.stride := by
  induction ds generalizing d z with
  | nil =>
    obtain ⟨y,hy,hne⟩ := peel_point h
    simp [spread_nil,point] at hne
    exact ⟨d,by simp,le_rfl,by omega⟩
  | cons e es ih =>
    obtain ⟨hs,hc⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨y,hy,hne⟩ := peel_point h
    obtain ⟨f,hf,hfe,hdeg⟩ := ih hc hne
    have := d.wid
    have := d.hstride
    unfold separated at hs
    exact ⟨f,List.mem_cons_of_mem _ hf,by omega,by omega⟩

variable (D : One)

/-- The last block is wider than the span of all unit positions plus
one first stride. -/
theorem first_outer (d e : Digit) (ds : List Digit) (hc : (d::e::ds).IsChain separated)
    (hp : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
      ((d::e::ds).map Digit.poly).prod) :
    ∃ f ∈ d::e::ds, separated d f ∧ D.u D.p + d.stride < (f.len:ℤ)*f.stride := by
  have h : spread (d::e::ds) point (D.u D.p) ≠ 0 := by
    rw [D.spread_eq _ hp]
    apply ne_of_gt
    refine sum_pos' (fun _ _ => by unfold point; split <;> norm_num) ?_
    exact ⟨D.p,by simp,by simp [point]⟩
  obtain ⟨hs,hc⟩ := List.isChain_cons_cons.mp hc
  obtain ⟨y,hy,hne⟩ := peel_point h
  obtain ⟨f,hf,hfe,hdeg⟩ := outer_point hc hne
  refine ⟨f,List.mem_cons_of_mem _ hf,hs.trans_le hfe,?_⟩
  unfold separated at hs
  omega

/-- The light weight is strictly below one half if the initial digit
has length at least three and there is a second digit. Either orientation
of the light position is allowed. -/
theorem first_half (d e : Digit) (ds : List Digit)
    (hchain : (d::e::ds).IsChain separated) (hl : 3 ≤ d.len) (hr : d.stride = D.r)
    (hp : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
      ((d::e::ds).map Digit.poly).prod) : D.a < 1/2 := by
  obtain ⟨f,hf,hs,hw⟩ := D.first_outer d e ds hchain hp
  have hd : d ∈ d::e::ds := by simp
  obtain ⟨rest,heq⟩ := split_digits hd hf hs
  have ht := D.ht
  have he := D.lt_end
  have hr' := D.hr
  have hm : D.u D.p < (f.len:ℤ)*f.stride := by omega
  have hz : D.b (D.t+2*d.stride-(f.len:ℤ)*f.stride) = 0 := by
    rcases le_or_gt (D.u D.p) (2*D.t) with h|h
    · exact (D.gap_advance_inner d f _ h hp hchain hd hf hm hs).1
    · exact D.neg _ (by omega)
  have hh : d.stride ≤ D.t := by omega
  obtain ⟨_,w,hmajor,hbin,hflat⟩ := D.extract_of_le d f rest hs hh (hp.trans heq)
  let S : Strip := ⟨D,d,f,hs,hh,w,hmajor,hbin,hflat⟩
  exact S.first_half_core hl hr (he.trans hm)
    (D.grid_zeros d f rest hs hl (hp.trans heq) (Or.inr rfl)) hz

end Letac.One
