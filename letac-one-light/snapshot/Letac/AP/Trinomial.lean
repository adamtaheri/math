module
public import Letac.AP.Make
public import Letac.AP.Sign

/-!
When there are just two unit labels the two-column comparison applies.
The argument follows Baravelli's trinomial theorem (2611.00674v3).
-/
@[expose] public section
noncomputable section
namespace Letac.AP
open Finset

variable (W : Raw)

private theorem two_mass (hp : W.p=1) (n : ℤ) :
    mass W n = W.b n + W.b (n-W.u 1) + W.a*W.b (n-W.t) := by
  simp [mass,hp,sum_range_succ,W.u0]

private theorem light_zero (n : ℤ) (h : C W n = 0) : W.b (n-W.t)=0 := by
  have hm := Cval W n
  rw [h,Int.cast_zero] at hm
  have hl := mass_mono n (Nat.zero_le W.p)
  have hz : W.a*W.b (n-W.t)=0 := by
    linarith [W.bn (n-W.u 0),mul_nonneg W.ha.le (W.bn (n-W.t))]
  exact (mul_eq_zero.mp hz).resolve_left W.ha.ne'

private theorem rise (hp : W.p=1) (n : ℤ) : C W (n-W.t) ≤ C W n + C W (n-W.u 1) := by
  have hc (i : ℤ) : C W i=0 ∨ C W i=1 := by unfold C;split <;> omega
  have hz : C W n=0 → C W (n-W.u 1)=0 → C W (n-W.t)=0 := by
    intro h h'
    have hm := Cval W (n-W.t)
    rw [two_mass W hp,light_zero W _ h,sub_right_comm n W.t,light_zero W _ h',
      zero_add,zero_add] at hm
    apply (hc _).resolve_right
    intro hone
    rw [hone,Int.cast_one] at hm
    linarith [W.small,mul_le_mul_of_nonneg_left (W.bound (n-W.t-W.t)) W.ha.le]
  have := hc n
  have := hc (n-W.u 1)
  have := hc (n-W.t)
  by_cases h : C W n = 0
  · by_cases h' : C W (n-W.u 1) = 0
    · rw [h,h',hz h h']; omega
    · omega
  · omega

namespace Array
variable {W} {B : Basis W.a} (A : Array W B)

include A in
private theorem all_full (i : ℕ) (hi : i ≤ B.d) : C W (i*W.t)=1 := by
  cases i with
  | zero => exact (A.full _ B.hd).1
  | succ i =>
    have hc : C W (↑(i+1)*W.t) ≠ 0 := by
      intro h
      have hz := light_zero W _ h
      rw [Nat.cast_succ, add_mul, one_mul,add_sub_cancel_right] at hz
      have hh := A.f0 (i+1) hi
      rw [F,zero_add,A.zero hz i hi] at hh
      contradiction
    unfold C at *
    split at hc
    · contradiction
    · exact ite_eq_right ‹_›

private def trinomial (hp : W.p=1) (hs : 2*W.t < W.u 1) : Tri where
  t := W.t
  s := W.u 1-W.t
  m := W.u 1
  ht := W.ht
  hts := by omega
  hm := by omega
  d := B.d
  hd := deg B
  e := B.e
  F := A.F
  C := C W
  J := A.J (W.u 1-W.t)
  cbin := fun n => by unfold C;split <;> omega
  jbin := A.binary _ (by rw [hp];omega)
  cneg := by
    intro n hn
    have := W.ht
    have := hr W
    simp [C,below_gap W (show n < W.u 1 by omega),W.neg _ hn,W.neg (n-W.t) (by omega)]
  jneg := by
    intro n hn
    apply sum_eq_zero
    intro i hi
    have h := mul_nonneg (show 0 ≤ (i:ℤ) by omega) (show 0 ≤ W.u 1-W.t by have := W.ht;omega)
    rw [A.fneg _ (Nat.le_of_lt_succ (mem_range.mp hi)) _ (by omega),mul_zero]
  rise := rise W hp
  e0 := B.e0
  different := different B
  neg := A.fneg
  f0 := A.f0
  fm := A.fr
  low := A.old
  vanish := by
    intro i hi
    have h := vanish W i hi
    rw [A.Voff _ (light_zero W _ h),h]
  full := A.all_full
  high := fun i hi => (A.full i hi).2
  recurs := by
    intro i hi n
    rw [←A.recurs i hi n,hp]
    simp [sum_range_succ,W.u0]
  forward := A.forward
  reverse := fun _ => rfl

end Array

theorem no_two_left (hp : W.p = 1) (h : 2*W.t < W.u W.p) : False := by
  obtain ⟨B⟩ := basis W
  choose Y hy using coordinates W B
  let A : Array W B := ⟨Y,hy⟩
  rw [hp] at h
  obtain ⟨Q⟩ := (A.trinomial hp h).have_cut
  exact Q.eliminate

end Letac.AP

namespace Letac

/-- A uniform convolution with a single lighter label needs at least three maxima. -/
theorem Raw.two_le (W : Raw) : 2 ≤ W.p := by
  by_contra h
  have hp : W.p = 1 := by have := W.hp;omega
  rcases lt_or_gt_of_ne W.off_center with h|h
  · exact AP.no_two_left W hp h
  obtain ⟨E,hu,hp',ht,-⟩ := W.reverse_exists
  have htop : E.u E.p = W.u W.p := by simp [hu,hp',Raw.flip,W.u0]
  exact AP.no_two_left E (by omega) (by omega)

end Letac
