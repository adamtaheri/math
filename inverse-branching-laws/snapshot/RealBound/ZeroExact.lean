import RealBound.ZeroFinite
import RealBound.Lower

/-! # Exact count on the neutral level

Each block has two coordinates with zero radicand. Recording signs only at
the other coordinates gives an injection into the same key set as in Lower.
-/

noncomputable section
namespace «GL».Excess
open Finset

variable {k n : ℕ}

private theorem forced_entry {δ : ℝ} {x : Vec k n} (hx : Good δ 0 x) (j : Fin k) (i : Fin n)
    (h : test i (gap x j) 1 = 0) : entry x (j,i) = 1 := by
  have he := hx.2.2.2.2 (j,i)
  change (entry x (j,i) - 1)^2 - δ * test i (gap x j) 1 = 0 * entry x (j,i) at he
  rw [h, mul_zero, sub_zero, zero_mul] at he
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)

private theorem encode_zero (hn : 2 ≤ n) {δ : ℝ} (hd : 0 < δ) :
    Nonempty ({x : Vec k n // Good δ 0 x} ↪ Key k n) := by
  let S (l : Fin n) := univ.filter (fun i : Fin n => 0 < test i (grid l) 1)
  let e (l : Fin n) : Fin (n-2) ≃ S l :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe (S l)).trans (test_card hn l))).symm
  let index (l : Fin n) (r : Fin (n-2)) := (e l r).val
  let V := {x : Vec k n // Good δ 0 x}
  choose pos hpos using fun (x : V) (j : Fin k) => zero_gap hn hd x.property j
  let signs (x : V) (j : Fin k) (r : Fin (n-2)) :=
    decide (entry x.val (j,index (pos x j) r) ≤ 1)
  let record (x : V) : Key k n :=
    (fun j => (pos x j,signs x j), fun j => decide (left x.val j ≤ right x.val j))
  refine ⟨⟨record,?_⟩⟩
  intro x y h
  have hh := Prod.mk.inj h
  have hp (j) : pos x j = pos y j := (Prod.mk.inj (congrFun hh.1 j)).1
  have hs (j) : signs x j = signs y j := (Prod.mk.inj (congrFun hh.1 j)).2
  have hg : gap x.val = gap y.val := by
    funext j
    rw [hpos x j, hpos y j, hp j]
  refine Subtype.ext (zero_unique x.property y.property hg ?_ ?_)
  · rintro ⟨j,i⟩
    by_cases hi : 0 < test i (grid (pos x j)) 1
    · have hm : i ∈ S (pos x j) := mem_filter.mpr ⟨mem_univ _,hi⟩
      obtain ⟨r,hr⟩ := (e (pos x j)).surjective ⟨i,hm⟩
      have he : index (pos x j) r = i := congrArg Subtype.val hr
      have hd' := congrFun (hs j) r
      simp only [signs, ← hp j, he] at hd'
      simpa using hd'
    · have hz : test i (gap x.val j) 1 = 0 := by
        rw [hpos x j]
        exact le_antisymm (not_lt.mp hi) (test_bounds hn _ _).1
      have hz' : test i (gap y.val j) 1 = 0 := by rw [← hg,hz]
      rw [forced_entry x.property j i hz,forced_entry y.property j i hz']
  · intro j
    simpa using congrFun hh.2 j

theorem zero_count (hk : 1 ≤ k) (hn : 2 ≤ n) {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/4) :
    Nat.card {x : Vec k n // Good δ 0 x} = 2*(n*2^(n-1))^k := by
  letI : Finite {x : Vec k n // Good δ 0 x} := (zero_finite hk hn hd).to_subtype
  obtain ⟨f⟩ := encode_zero (k := k) hn hd
  obtain ⟨g⟩ := many hk hn hd hu
  rw [← key_size k n hn]
  exact le_antisymm (Nat.card_le_card_of_injective f f.injective)
    (Nat.card_le_card_of_injective g g.injective)

end «GL».Excess
