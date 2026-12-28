import Packing.CountC

/-! # Upper bound for the number of kept half-edges -/

open Finset

namespace Packing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Upper bound.** `S`, `B` are as in `Hier.exists_charged`. -/
theorem upper (hV : 2 ≤ Fintype.card V) (G : SimpleGraph V) {l : ℕ} (χ : Sym2 V → Fin l) (hχ : Best G χ)
    (S B : Finset (V × Finset V))
    (hS : ∀ s ∈ S, s.1 ∈ (hier hV (col G χ) l).I (len V) ∧ s.1 ∈ s.2 ∧
      ∃ i < len V, s.2 ∈ fam (col G χ) l (i + 1))
    (hB : ∀ Tk : Finset (V × Finset V),
        (∀ t ∈ Tk, t.1 ∈ (hier hV (col G χ) l).I (len V) ∧ t.1 ∈ t.2 ∧ ∃ a ≤ len V, t.2 ∈ fam (col G χ) l a) →
        (∀ t ∈ Tk, ∀ t' ∈ Tk, t ≠ t' → t.1 = t'.1 → ¬ t.2 ⊆ t'.2) →
        ∀ U ⊆ Tk, (∀ t ∈ U, ¬ ∃ s ∈ S, s.1 = t.1 ∧ t.2 ⊆ s.2) →
          U.card ≤ ((hier hV (col G χ) l).I (len V)).card + B.card) :
    (kept G (chunks (col G χ) l) ((hier hV (col G χ) l).R (len V)) S).card + 2 * S.card ≤
      4 * l * (hier hV (col G χ) l).rho (len V) univ + 2 * l * B.card +
        2 * ∑ s ∈ S, (hier hV (col G χ) l).rho (len V) s.2 := by
  classical
  have h1 := cntCf_card G (hier hV (col G χ) l) (len V) S fun s hs => (hS s hs).2.2
  -- split a set of adjacent pairs into the classes
  have hsplit : ∀ X : Finset (V × V), (∀ e ∈ X, G.Adj e.1 e.2) →
      X.card = ∑ j ∈ range l, (X.filter fun e => (col G χ j).Adj e.1 e.2).card := by
    intro X hX
    rw [Finset.card_eq_sum_card_fiberwise (f := fun e : V × V => (χ s(e.1, e.2) : ℕ)) (t := range l)
      (fun e _ => Finset.mem_coe.2 (Finset.mem_range.2 (χ s(e.1, e.2)).2))]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply Finset.filter_congr
    intro e he
    exact ⟨fun h => ⟨hX e he, h⟩, fun h => h.2⟩
  have h2 := hsplit (kept G (chunks (col G χ) l) ((hier hV (col G χ) l).R (len V)) S) (by
    intro e he
    rw [kept, Finset.mem_filter, Eo, Finset.mem_filter] at he
    exact he.1.2.1)
  have h3 := hsplit (cntCf G (hier hV (col G χ) l) (len V) S) (by
    intro e he
    rw [cntCf, Finset.mem_filter] at he
    exact he.2.1)
  have h4 := Finset.sum_le_sum fun j (hj : j ∈ range l) => cnt_class hV G χ hχ (Finset.mem_range.1 hj) S hB
  rw [← h2, Finset.sum_add_distrib, ← h3, Finset.sum_const, Finset.card_range, smul_eq_mul] at h4
  have h5 : l * (4 * (hier hV (col G χ) l).rho (len V) univ + 2 * B.card) =
      4 * l * (hier hV (col G χ) l).rho (len V) univ + 2 * l * B.card := by ring
  omega

end Packing
