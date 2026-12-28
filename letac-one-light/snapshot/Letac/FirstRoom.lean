module
public import Letac.GapAdvance
import Letac.Unique
import Letac.FirstCycle
import Mathlib.Algebra.Polynomial.Coeff

/-! Space inside a chain of at least three separated progressions. -/
public section
noncomputable section
namespace Letac
open Finset Polynomial

theorem One.first_stride (D : One) {d e : Digit} {ds : List Digit}
    (hc : (d::e::ds).IsChain separated)
    (hp : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
      ((d::e::ds).map Digit.poly).prod) : d.stride = D.r := by
  have hr := D.hr
  have hs := d.hstride
  apply le_antisymm
  · by_contra! hn
    have h := Digit.initial hc (show D.r.toNat < d.stride.toNat by omega)
    rw [← hp,ite_eq_right (by omega)] at h
    change lcoeff ℤ D.r.toNat _ = _ at h
    rw [map_sum] at h
    simp only [lcoeff_apply, coeff_X_pow] at h
    have he : 0 < ∑ i ∈ range (D.p+1), if D.r.toNat = (D.u i).toNat then (1:ℤ) else 0 :=
      sum_pos' (fun _ _ => by split <;> omega)
        ⟨1,mem_range.mpr (by have := D.hp; omega),by simp [D.u1]⟩
    omega
  · have he : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
        e.poly * (d.poly * (ds.map Digit.poly).prod) := by
      simp only [hp,List.map_cons,List.prod_cons,mul_left_comm]
    obtain ⟨i,hi,h⟩ := D.grid_member d e ds he 0 1
      (by have := e.hlen; omega) d.hlen
    simp only [Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,zero_add] at h
    rcases Nat.eq_zero_or_pos i with h0|h0
    · rw [h0,D.u0] at h; omega
    · rw [← h]; exact D.ub hi h0

namespace Digit

theorem top_room {d : Digit} {ds : List Digit}
    (hc : (d::ds).IsChain separated) :
    ∃ v ∈ d::ds, span (d::ds)+d.stride ≤ (v.len:ℤ)*v.stride := by
  induction ds generalizing d with
  | nil => exact ⟨d,by simp,by simp [span]⟩
  | cons e ds ih =>
    obtain ⟨hs,hc'⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨v,hv,h⟩ := ih hc'
    refine ⟨v,List.mem_cons_of_mem _ hv,?_⟩
    unfold separated at hs
    rw [span]
    omega

theorem three_room {d e f : Digit} {ds : List Digit}
    (hc : (d::e::f::ds).IsChain separated) :
    4*((d.len:ℤ)*d.stride)-d.stride < span (d::e::f::ds) ∧
    ∃ v ∈ d::e::f::ds, 2*((d.len:ℤ)*d.stride) < v.stride ∧
      span (d::e::f::ds)+d.stride < (v.len:ℤ)*v.stride := by
  have ⟨hs,hc'⟩ := List.isChain_cons_cons.mp hc
  have ⟨hg,hc''⟩ := List.isChain_cons_cons.mp hc'
  have := e.wid
  have := f.wid
  have := span_nonneg ds
  unfold separated at hs hg
  constructor
  · rw [span,span,span]; omega
  obtain ⟨v,hv,h⟩ := top_room hc''
  refine ⟨v, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv),?_,?_⟩
  · have : f.stride ≤ v.stride := by
      rcases List.mem_cons.mp hv with h|h
      · rw [h]
      · have := f.hstride
        have := One.later_strides hc'' v h
        omega
    omega
  · rw [span,span]; omega

end Digit
end Letac
