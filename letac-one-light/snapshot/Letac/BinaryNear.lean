module
public import Letac.FirstBinaryHalf
public import Letac.Orient
import Letac.FirstHalf

/-! Reverse the orientation used to obtain the initial weight bound. -/
public section
noncomputable section
namespace Letac
open Finset Polynomial

theorem One.near_partner (D : One) (ht : D.u D.p ≤ 2*D.t) :
    ∃ W : Weak, W.u = D.u ∧ W.p = D.p ∧ W.a = D.a ∧
      W.t = D.u D.p-D.t ∧ 2*W.t < W.u W.p := by
  have hp := D.hp
  have hr := D.hr
  have hrt := D.ht
  have he := D.lt_end
  have hn : D.u D.p ≠ 2*D.t := by
    intro h
    have hz := D.unit_zero D.b0 le_rfl (Nat.zero_le _) (show D.p ≠ 0 by omega)
    rw [D.u0,zero_add,sub_zero,h,two_mul] at hz
    exact D.second_positive.ne' hz
  have hp2 : 2 ≤ D.p := by
    by_contra! h
    rw [show D.p=1 by omega,D.u1] at he
    omega
  let E : Weak := {
    p := D.p, hp := hp2, u := D.u, t := D.t, a := D.a, b := D.b
    u0 := D.u0
    inc := fun hik hk => by have := D.sep hik hk; omega
    symm := D.symm, ht := by omega
    lt_end := D.lt_end, off := D.off, ha := D.ha, small := D.small
    b0 := D.b0, bn := D.bn, bound := D.bound, neg := D.neg
    finite := D.finite, flat := D.flat }
  obtain ⟨W,h₁,h₂,h₃,h₄⟩ := E.reverse_exists
  refine ⟨W,h₁,h₂,h₄,h₃,?_⟩
  rw [h₁,h₂,h₃]
  change 2*(D.u D.p-D.t) < D.u D.p
  omega

theorem Flat.near_partner {A B : Die} (h : Flat A B) (hl : A.oneLight)
    {d e : Digit} {ds : List Digit} (hc : (d::e::ds).IsChain separated)
    (hp : A.indicator = ((d::e::ds).map Digit.poly).prod) :
    ∃ W : Weak, W.u 1 = d.stride ∧ 2*W.t < W.u W.p ∧
      W.a < 1/2 ∧ W.a * 3 ≠ 1 ∧
      (∑ i ∈ range (W.p+1), (X : ℤ[X]) ^ (W.u i).toNat) =
        ((d::e::ds).map Digit.poly).prod := by
  obtain ⟨D,ht,hp',-⟩ := h.oriented_digits hl hp
  obtain ⟨W,hu,hn,ha,-,ht'⟩ := D.near_partner ht
  refine ⟨W,?_,ht',?_,?_,?_⟩
  · rw [hu,D.u1,D.first_stride hc hp']
  · rw [ha]; exact D.chain_half hc hp'
  · rw [ha]; simpa using D.no_reciprocal 3 (by decide)
  · rw [hu,hn]; exact hp'

end Letac
