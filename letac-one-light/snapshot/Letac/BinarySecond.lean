module
public import Letac.BinaryMiddle
import Letac.FirstHalf
import Letac.Runs

/-! The three weights used in the square contradiction, including all
intermediate progressions. -/
public section
noncomputable section
namespace Letac
open Finset Polynomial
namespace Strip
open Letac.One
variable (S : Strip)

private theorem top_zero {x : ℤ} (he : S.W (S.D.t+x) = S.T x) :
    S.W (S.D.t+x-S.v) = 0 := by
  have ht := block.two (r := S.v) (L := S.e.len) (k := 1)
    S.e.hlen (by decide) S.Wn (S.D.t+x)
  simp only [Nat.cast_one,one_mul] at ht
  unfold T at he
  linarith only [ht,he,S.Wn (S.D.t+x-S.v)]

private theorem pair_full {x : ℤ} (hf : S.D.b x + S.D.b (x-S.r) = 1) :
    S.W x = 1 := by
  linarith only [hf,S.major x,S.major (x-S.r),S.next x,S.bound x]

private theorem after_pair {ds : List Digit} (hw : S.w = spread ds S.D.b)
    (hl : S.d.len = 2) {x : ℤ} (hx : x < S.N)
    (hm : ∀ u ∈ ds, x+u.stride < S.N) (hf : S.D.b x + S.D.b (x-S.r) = 1)
    (hb : 0 < S.D.b x) (he : S.w (S.D.t+x-S.r) = S.D.b (S.D.t+x-S.r))
    (hp : 0 < S.D.b (S.D.t+x-S.r)) :
    S.w (S.D.t+x) = S.D.b (S.D.t+x) ∧
      S.D.b (S.D.t+x) = 1 - S.D.a*S.D.b x - S.D.b (S.D.t+x-S.r) ∧
      S.D.b (S.D.t+x-S.v) = 0 := by
  obtain ⟨z₁,z₂,z₃⟩ := S.neighbors (S.pair_full hf)
  obtain ⟨ht,hwt,hup⟩ := S.pair_values hx hb z₁ z₂ z₃
  have hraw := S.raw_at hw hm (fun _ hu => S.filledOff hw hf hu) hup
    (add_pos_of_nonneg_of_pos (S.D.bn _) hp)
  refine ⟨hraw,?_,?_⟩
  · rw [ht] at hwt
    simp [W, hl, block, sum_range_succ,hraw,he] at hwt
    linarith only [hwt]
  · exact le_antisymm ((S.bW _).trans (S.top_zero hwt).le) (S.D.bn _)

private theorem values {ds : List Digit} (hw : S.w = spread ds S.D.b)
    (hr : S.r = S.D.r) (hl : S.d.len = 2)
    (hv : 2*S.r < S.v) (ht : S.D.t+2*S.r < S.N)
    (hmid : ∀ u ∈ ds, 2*S.r < u.stride ∧ u.stride < S.v ∧
      S.D.t+2*S.r+u.stride < S.N) (ha : S.D.a < 1/2)
    (hb : S.D.b (S.D.t+2*S.r) = 1-S.D.a)
    (hp : (∑ i ∈ range (S.D.p+1), (X : ℤ[X]) ^ (S.D.u i).toNat) =
      S.e.poly * (S.d.poly * (ds.map Digit.poly).prod)) :
    S.D.b (2*S.D.t) = 1-S.D.a+S.D.a^2 ∧
    S.D.b (2*S.D.t+S.r) = S.D.a-2*S.D.a^2 ∧
    S.D.b (2*S.D.t+2*S.r) = 1-2*S.D.a+3*S.D.a^2 ∧
    (∀ i : ℤ, -1 ≤ i → i ≤ 1 → S.D.b (2*S.D.t+i*S.r-S.v) = 0) ∧
    S.D.b (2*S.D.t-S.r) = 0 := by
  classical
  have hd := S.hr
  have hpos := S.D.ha
  have hs : S.D.b S.D.t = 1-S.D.a := by simpa using S.D.low_unit S.D.hr S.D.b0
  have hs' : 0 < S.D.b S.D.t := by linarith only [ha,hs]
  have har : S.D.b (S.D.t+S.r) = S.D.a := by rw [hr,S.D.at_r]
  obtain ⟨z₁,z₂,z₃,z₄,z₅,-⟩ := S.gridOff S.d ds hr.ge
    (show S.r < S.v by omega) hp
  have off (u : Digit) (hu : u ∈ ds) : S.Off S.D.t u.stride := by
    obtain ⟨h₁,h₂,h₃⟩ := hmid u hu
    have he : S.D.r < u.stride := by omega
    have h := (List.perm_cons_erase hu).map Digit.poly
    have hg := S.gridOff u (S.d::ds.erase u) he.le h₂ (by
      rw [hp,h.prod_eq,List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,mul_left_comm S.d.poly])
    exact hg.2.2.2.2.2 he
  obtain ⟨ht0,hw0,hup⟩ := S.pair_values (by omega : S.D.t < S.N) hs' z₁ z₂ z₃
  have raw := S.raw_at hw (fun u hu => by have := (hmid u hu).2.2; omega)
    off hup (add_pos_of_pos_of_nonneg S.D.second_positive (S.D.bn _))
  have h0 := S.leftEntry hr ha (by omega) ⟨z₁,z₂,z₃,z₄,z₅⟩
  have zlo : S.D.b (S.D.t+S.D.t-S.r) = 0 := by
    rw [hs] at ht0
    linarith only [S.next (S.D.t+S.D.t),ht0,hw0,h0,S.major (S.D.t+S.D.t-S.r),
      S.D.bn (S.D.t+S.D.t-S.r)]
  have h0' : S.D.b (S.D.t+S.D.t) = 1-S.D.a+S.D.a^2 := by rw [← raw,h0]; ring
  have e1 : S.D.t+(S.D.t+S.r)-S.r = S.D.t+S.D.t := by omega
  obtain ⟨raw1,h1,z1⟩ := S.after_pair hw hl (by omega : S.D.t+S.r < S.N)
    (fun u hu => by have := (hmid u hu).2.2; omega)
    (by rw [har,add_sub_cancel_right,hs]; ring)
    (by rw [har];exact hpos) (by rwa [e1]) (by rw [e1]; exact S.D.second_positive)
  rw [har,e1,h0'] at h1
  have h1' : S.D.b (S.D.t+(S.D.t+S.r)) = S.D.a-2*S.D.a^2 := by rw [h1]; ring
  have hp1 : 0 < S.D.b (S.D.t+(S.D.t+S.r)) := by
    linarith only [h1',mul_pos hpos (show 0 < 1-2*S.D.a by linarith only [ha])]
  have e2 : S.D.t+(S.D.t+2*S.r)-S.r = S.D.t+(S.D.t+S.r) := by omega
  obtain ⟨-,h2,-⟩ := S.after_pair hw hl ht (fun u hu => (hmid u hu).2.2)
    (by rw [hb,show S.D.t+2*S.r-S.r = S.D.t+S.r by omega,har];ring)
    (by linarith only [hb,ha]) (by rwa [e2]) (by rwa [e2])
  rw [hb,e2,h1'] at h2
  rw [two_mul S.D.t]
  refine ⟨h0', by rwa [add_assoc], by rw [add_assoc,h2]; ring,?_,zlo⟩
  have z := S.top_zero hw0
  intro i hi hi'
  rcases (show i = -1 ∨ i = 0 ∨ i = 1 by omega) with rfl|rfl|rfl
  · rw [show S.D.t+S.D.t+ -1*S.r-S.v = S.D.t+S.D.t-S.v-S.r by omega]
    set n := S.D.t+S.D.t-S.v
    linarith only [z,S.next n,S.wn n,S.major (n-S.r),S.D.bn (n-S.r)]
  · simp only [zero_mul,add_zero]
    exact le_antisymm ((S.bW _).trans z.le) (S.D.bn _)
  · rwa [one_mul,add_assoc]

end Strip
namespace One

/-- Exact weights in the three positions starting at twice the light
offset when the shortest progression has length two. -/
theorem binary_second (D : One) (d v : Digit) (ds : List Digit)
    (hr : d.stride = D.r) (hl : d.len = 2)
    (hv : 2*D.r < v.stride) (ht : D.t+2*D.r < (v.len:ℤ)*v.stride)
    (hmid : ∀ u ∈ ds, 2*D.r < u.stride ∧ u.stride < v.stride ∧
      D.t+2*D.r+u.stride < (v.len:ℤ)*v.stride)
    (ha : D.a < 1/2) (hb : D.b (D.t+2*D.r) = 1-D.a)
    (hp : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
      v.poly * (d.poly * (ds.map Digit.poly).prod)) :
    D.b (2*D.t) = 1-D.a+D.a^2 ∧
    D.b (2*D.t+D.r) = D.a-2*D.a^2 ∧
    D.b (2*D.t+2*D.r) = 1-2*D.a+3*D.a^2 ∧
    (∀ i : ℤ, -1 ≤ i → i ≤ 1 → D.b (2*D.t+i*D.r-v.stride) = 0) ∧
    D.b (2*D.t-D.r) = 0 := by
  rw [← hr] at hv ht hmid hb ⊢
  have hs : separated d v := by simpa [separated,hl] using hv
  have hh : d.stride ≤ D.t := hr.le.trans D.ht.le
  obtain ⟨h₁,h₂,h₃⟩ := D.extracted d v ds hs hh hp
  let S : Strip := ⟨D,d,v,hs,hh,spread ds D.b,h₁,h₂,h₃⟩
  exact S.values (ds := ds) rfl hr hl hv ht hmid ha hb hp

end One
end Letac
