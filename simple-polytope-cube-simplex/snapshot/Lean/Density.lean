import Pair
import Linear
import Counts
import Moment
import Simplex
import Box

namespace Kalai.Cell
open Finset

variable {P : Cell} {d k ℓ : ℕ}

/-- The chosen increasing directions give one source and one sink on every
face through rank k. A generic linear height supplies such a choice. -/
structure Extremes (P : Cell) (k : ℕ) (out : ℕ → Finset ℕ) : Prop where
  sub : ∀ x ∈ P.V, out x ⊆ P.D x
  source : ∀ j ≤ k, ∀ s ∈ P.faces j, ∃! x, x ∈ (P.face s).V ∧ (P.face s).D x ⊆ out x
  sink : ∀ j ≤ k, ∀ s ∈ P.faces j, ∃! x, x ∈ (P.face s).V ∧ (P.face s).D x ⊆ P.D x \ out x

private theorem ranks (hv : P.Valid d) (out : ℕ → Finset ℕ) (he : P.Extremes k out)
    (j : ℕ) (hj : j < k) :
    (d - 2*j) * (P.faces j).card ≤ 2 * (j+1) * (P.faces (j+1)).card := by
  have hp (i : ℕ) (hi : i ≤ k) :
      (∑ x ∈ P.V, (out x).card.choose i) = (P.faces i).card :=
    sourceCount hv i out he.sub (he.source i hi)
  have hm (i : ℕ) (hi : i ≤ k) :
      (∑ x ∈ P.V, (d - (out x).card).choose i) = (P.faces i).card := by
    rw [← sourceCount hv i (fun x => P.D x \ out x) (fun _ _ => sdiff_subset) (he.sink i hi)]
    apply sum_congr rfl
    intro x hx
    rw [card_sdiff_of_subset (he.sub x hx), hv.rank x hx]
  exact pairCount P.V (fun x => (out x).card) d j _ _
    (fun x hx => (card_le_card (he.sub x hx)).trans (hv.rank x hx).le)
    (hp j hj.le) (hm j hj.le) (hp (j+1) hj) (hm (j+1) hj)

private theorem large_rank (hk : 3 ≤ k) (hℓ : 3 ≤ ℓ) :
    2*k ≤ (ℓ-1) * k.choose 2 := by
  calc
    2*k = k*2 := Nat.mul_comm _ _
    _ ≤ k*(k-1) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*k.choose 2 := (Nat.two_mul_choose_two k).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

private theorem step_mass (hv : P.Valid d) (hk : 3 ≤ k) (hℓ : 3 ≤ ℓ)
    (hd : (ℓ-1) * k.choose 2 < d)
    (hb : ∀ x ∈ P.V, ∀ i ∈ P.D x,
      ((P.D x).filter (fun a => P.lab x a = P.lab x i)).card ≤ ℓ - 1)
    (j : ℕ) (hj : j < k) :
    (j+1) * (∑ s ∈ P.faces (j+1), (P.face s).W) ≤
    (d - 2*j + (ℓ-1)*j) * (∑ s ∈ P.faces j, (P.face s).W) := by
  have hdim := large_rank hk hℓ
  have h1 : ℓ - 1 = ℓ - 2 + 1 := by omega
  have he : d - 2*j + (ℓ-1)*j = d - j + j*(ℓ-2) := by
    rw [h1, Nat.add_mul, Nat.one_mul, Nat.mul_comm (ℓ-2)]
    omega
  rw [flags hv, flags hv, he, mul_sum, mul_sum]
  apply sum_le_sum
  intro x hx
  have hb' := hb x hx
  rw [h1] at hb'
  have hs := momentStep (P.lab x) (P.D x) (ℓ - 2) j hb'
  rw [hv.rank x hx] at hs
  exact hs

/-- Quantitative theorem for odd and even ranks.
B = (ℓ-1) binom(k,2). In the absence of an ℓ-simplex, (d-B) times the
number of noncubes is strictly less than 4B times the face count. -/
theorem density (hv : P.Valid d) (hk : 3 ≤ k) (hℓ : 3 ≤ ℓ)
    (hd : (ℓ-1) * k.choose 2 < d)
    (hthin : ∀ s ∈ P.faces ℓ, (P.face s).Thin)
    (hconn : ∀ s ∈ P.faces ℓ, (P.face s).Connected)
    (out : ℕ → Finset ℕ) (he : P.Extremes k out) :
    (∃ s ∈ P.faces ℓ, (P.face s).V.card = ℓ+1) ∨
    ((d - (ℓ-1)*k.choose 2) * (P.bad k).card <
      4 * ((ℓ-1)*k.choose 2) * (P.faces k).card) := by
  rcases simplexOrBound hv ℓ hthin hconn with h | hb
  · exact .inl h
  right
  let B := (ℓ-1)*k.choose 2
  let f := fun j => (P.faces j).card
  let M := fun j => ∑ s ∈ P.faces j, (P.face s).W
  have hzero : M 0 = f 0 := by
    unfold M f
    rw [flags hv, faces_zero hv]
    simp [wt]
  have hdim := large_rank hk hℓ
  have hfk : 0 < f k := faces_pos hv (by omega)
  have hi : (d-B)*M k < d * 2^k * f k :=
    ratio d k (ℓ-1) M f hk (by omega) hd hzero hfk
      (step_mass hv hk hℓ hd hb) (ranks hv out he)
  have hbound : (d-B) * (4 * f k + (P.bad k).card) < 4 * d * f k := by
    have t : 2^k * ((d-B) * (4 * f k + (P.bad k).card)) < 2^k * (4 * d * f k) := by
      calc
        _ = (d-B) * (2^k * (4 * f k + (P.bad k).card)) := by ring
        _ ≤ (d-B) * (4 * M k) := Nat.mul_le_mul_left _ (weighted_count hv k)
        _ = 4 * ((d-B) * M k) := by ring
        _ < 4 * (d * 2^k * f k) := Nat.mul_lt_mul_of_pos_left hi (by decide)
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_left t
  have hsplit : 4 * d * f k = (d-B) * (4*f k) + 4 * B * f k := by
    calc
      _ = 4 * ((d-B)+B) * f k := by rw [Nat.sub_add_cancel (show B ≤ d from hd.le)]
      _ = _ := by ring
  rw [hsplit, Nat.mul_add (d-B)] at hbound
  exact Nat.lt_of_add_lt_add_left hbound

/-- Polynomial cube-simplex threshold for all dimensions. -/
theorem polynomial (hv : P.Valid d) (hk : 3 ≤ k) (hℓ : 3 ≤ ℓ)
    (hd : 5 * ((ℓ-1) * k.choose 2) ≤ d)
    (hthin : ∀ s ∈ P.faces ℓ, (P.face s).Thin)
    (hconn : ∀ s ∈ P.faces ℓ, (P.face s).Connected)
    (out : ℕ → Finset ℕ) (he : P.Extremes k out) :
    (∃ s ∈ P.faces ℓ, (P.face s).V.card = ℓ+1) ∨
    (∃ s ∈ P.faces k, (P.face s).Cube) := by
  have hdim := large_rank hk hℓ
  have hp : (ℓ-1) * k.choose 2 < d := by omega
  rcases density hv hk hℓ hp hthin hconn out he with h|hc
  · exact .inl h
  right
  apply alt
  by_contra! hge
  have hcmp : 4 * ((ℓ-1)*k.choose 2) ≤ d - (ℓ-1)*k.choose 2 := by omega
  exact hc.not_ge (Nat.mul_le_mul hcmp hge)

end Kalai.Cell

#print axioms Kalai.Cell.gap
#print axioms Kalai.Cell.cube_representation
#print axioms Kalai.Cell.density
#print axioms Kalai.Cell.polynomial
