module
public import Letac.Basic

@[expose] public section
namespace Letac
open Finset

/-- A nonnegative strictly lower triangular matrix with reflection symmetry
across the antidiagonal and constant positive-index row sums is supported on
the first subdiagonal. -/
theorem triangular {p : ℕ} {M : ℕ → ℕ → ℝ} {a : ℝ}
    (hn : ∀ i ≤ p, ∀ k ≤ p, 0 ≤ M i k)
    (hu : ∀ i ≤ p, ∀ k ≤ p, i ≤ k → M i k = 0)
    (hs : ∀ i ≤ p, ∀ k ≤ p, M i k = M (p-k) (p-i))
    (hr : ∀ i ≤ p, 0 < i → (∑ k ∈ range (p+1), M i k) = a) :
    ∀ i ≤ p, ∀ k < i, M i k = if i = k+1 then a else 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi k hk
    -- The subdiagonal entry already found in row j+1 fills the reflected row p-j.
    have hzero : ∀ j, j+1 < i → M i j = 0 := by
      intro j hj
      have hfull : M (p-j) (p-(j+1)) = a := by
        rw [← hs (j+1) (by omega) j (by omega), ih (j+1) hj (by omega) j (by omega),
          ite_eq_left rfl]
      have hsub : ({p-(j+1), p-i} : Finset ℕ) ⊆ range (p+1) := by
        simp only [insert_subset_iff, singleton_subset_iff, mem_range]
        omega
      have hle := sum_le_sum_of_subset_of_nonneg (f := M (p-j)) hsub
        (fun l hl _ => hn _ (by omega) l (Nat.le_of_lt_succ (mem_range.mp hl)))
      rw [hr _ (by omega) (by omega), sum_pair (by omega), hfull] at hle
      rw [hs i hi j (by omega)]
      exact le_antisymm (by linarith) (hn _ (by omega) _ (by omega))
    split
    · have hsum := hr i hi (by omega)
      rw [sum_eq_single_of_mem k (mem_range.mpr (by omega))] at hsum
      · exact hsum
      · intro j hj hne
        have hj' := mem_range.mp hj
        by_cases hij : i ≤ j
        · exact hu i hi j (by omega) hij
        · exact hzero j (by omega)
    · exact hzero k (by omega)

end Letac
