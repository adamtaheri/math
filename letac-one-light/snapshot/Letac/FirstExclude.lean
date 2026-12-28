module
public import Letac.FirstRoom
import Letac.FirstReturn
import Letac.FirstCycle
import Letac.FirstHalf
import Letac.Grid

/-! With at least two progression factors, the first length must be two. -/
public section
noncomputable section
namespace Letac
open Finset Polynomial

theorem One.first_two (D : One) (d e : Digit) (ds : List Digit)
    (hc : (d::e::ds).IsChain separated) (ht : D.u D.p ≤ 2*D.t)
    (hp : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
      ((d::e::ds).map Digit.poly).prod) : d.len = 2 := by
  have hr := D.first_stride hc hp
  have hn := D.length_eq _ hp
  have hd := d.hstride
  have hm := D.lt_end
  by_contra h
  have hl : 3 ≤ d.len := by have := d.hlen; omega
  have ha := D.first_half d e _ hc hl hr hp
  obtain ⟨v,hv,hs,hN⟩ := D.first_outer d e ds hc hp
  obtain ⟨rest,he⟩ := split_digits (show d ∈ d::e::ds by simp) hv hs
  obtain ⟨hle,w,hmajor,hbin,hflat⟩ := D.extract d v rest hs ht (hp.trans he)
  let S : Strip := ⟨D,d,v,hs,hle,w,hmajor,hbin,hflat⟩
  obtain ⟨hcy,hb,hz⟩ := D.first_cycle d e _ hc hr hl
    (by
      rw [←hr]
      rw [Digit.span,Digit.span] at hn
      have := e.wid
      have := Digit.span_nonneg ds
      omega) hp
  rw [← hr] at hcy hb hz
  apply S.exclude_cycle hr hl ha
    (show D.t+d.stride < (v.len:ℤ)*v.stride by omega)
    (D.grid_zeros d v rest hs hl (hp.trans he) (Or.inr rfl)) hcy hb
  rw [sub_mul,one_mul] at hz
  exact hz

theorem Flat.first_two {A B : Die} (h : Flat A B) (hl : A.oneLight)
    {d e : Digit} {ds : List Digit} (hc : (d::e::ds).IsChain separated)
    (hp : A.indicator = ((d::e::ds).map Digit.poly).prod) : d.len = 2 := by
  obtain ⟨D,ht,hp',-⟩ := h.oriented_digits hl hp
  exact D.first_two d e ds hc ht hp'

/-- When a single label has probability below the maximum, if the
maximum labels factor into at least two strictly separated progressions,
the progression of smallest stride has exactly two terms. -/
theorem FinitePMF.Independent.first_two {P Q : FinitePMF} {joint : ℤ → ℤ → ℝ}
    (h : P.Independent Q joint)
    (hu : FinitePMF.UniformOn (FinitePMF.attainable P Q) (FinitePMF.sumProb P Q joint))
    (hl : P.toDie.oneLight)
    {d e : Digit} {ds : List Digit} (hc : (d::e::ds).IsChain separated)
    (hp : P.toDie.indicator = ((d::e::ds).map Digit.poly).prod) : d.len = 2 :=
  Flat.first_two (h.uniformSum_iff_flat.mp hu) hl hc hp

end Letac
