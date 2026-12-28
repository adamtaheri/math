module
public import Letac.One

/-! The first and second moments of the coefficients agree for sums and differences. -/
@[expose] public section
noncomputable section
namespace Letac.One
open Finset
variable (D : One)

/-- Total weight of representations of n as a difference of labels. -/
def diff (n : ℤ) := (∑ i ∈ range (D.p+1), D.b (D.u i - n)) + D.a * D.b (D.t - n)

private theorem reflect_sum {S : Finset ℤ} {f g : ℤ → ℝ} (z : ℤ)
    (hf : ∀ n, f n ≠ 0 → n ∈ S) (hg : ∀ n, g n ≠ 0 → n ∈ S)
    (h : ∀ n, f n = g (z-n)) : ∑ n ∈ S, f n = ∑ n ∈ S, g n := by
  refine sum_bij_ne_zero (fun n _ _ => z-n) ?_ ?_ ?_ (fun n _ _ => h n)
  · intro n _ hn
    exact hg _ ((h n) ▸ hn)
  · intro n _ _ m _ _ he
    omega
  · intro m _ hm
    have hn : f (z-m) ≠ 0 := by rw [h, sub_sub_cancel]; exact hm
    exact ⟨z-m, hf _ hn, hn, sub_sub_cancel _ _⟩

/-- Reflecting the total about half the sum of two fixed first-die labels
interchanges the two second-die factors in a term of the square. -/
theorem energy : ∃ S : Finset ℤ, 0 ∈ S ∧ ∑ n ∈ S, ((D.diff n)^2 - D.diff n) = 0 := by
  -- Include the light label as the last index.
  let I := range (D.p+1+1)
  let X (i : ℕ) := if i = D.p+1 then D.t else D.u i
  let A (i : ℕ) : ℝ := if i = D.p+1 then D.a else 1
  have expand (w : ℤ → ℝ) :
      (∑ i ∈ I, A i * w (X i)) = (∑ i ∈ range (D.p+1), w (D.u i)) + D.a * w D.t := by
    unfold I
    rw [sum_range_succ]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      simp [A, X, (mem_range.mp hi).ne]
    · simp [A, X]
  let F (n : ℤ) (i : ℕ) := A i * D.b (X i-n)
  let G (n : ℤ) (i : ℕ) := A i * D.b (n-X i)
  have hd (n : ℤ) : D.diff n = ∑ i ∈ I, F n i := (expand (fun x => D.b (x-n))).symm
  have hm (n : ℤ) : D.mass n = ∑ i ∈ I, G n i := (expand (fun x => D.b (n-x))).symm
  -- A common finite set containing all possible sums and differences.
  obtain ⟨N, hN⟩ := D.finite
  let B := (range (N.toNat+1)).image (fun j : ℕ => (j : ℤ))
  have hb : ∀ j, D.b j ≠ 0 → j ∈ B := by
    intro j hj
    have h0 : 0 ≤ j := le_of_not_gt fun h => hj (D.neg j h)
    have h1 : j ≤ N := le_of_not_gt fun h => hj (hN j h)
    exact mem_image.mpr ⟨j.toNat, mem_range.mpr (by omega), Int.toNat_of_nonneg h0⟩
  let S := insert 0 (I.biUnion fun i => (B.image (X i - ·)) ∪ (B.image (X i + ·)))
  have hf (i : ℕ) (hi : i ∈ I) (n : ℤ) (h : F n i ≠ 0) : n ∈ S :=
    mem_insert_of_mem (mem_biUnion.mpr ⟨i,hi,mem_union_left _ (mem_image.mpr
      ⟨X i-n, hb _ (right_ne_zero_of_mul h), sub_sub_cancel _ _⟩)⟩)
  have hg (i : ℕ) (hi : i ∈ I) (n : ℤ) (h : G n i ≠ 0) : n ∈ S :=
    mem_insert_of_mem (mem_biUnion.mpr ⟨i,hi,mem_union_right _ (mem_image.mpr
      ⟨n-X i, hb _ (right_ne_zero_of_mul h), add_sub_cancel _ _⟩)⟩)
  have h₁ : ∑ n ∈ S, D.diff n = ∑ n ∈ S, D.mass n := by
    simp only [hd, hm]
    rw [sum_comm, sum_comm (s := S)]
    refine sum_congr rfl fun i hi => reflect_sum (X i + X i) (hf i hi) (hg i hi) ?_
    intro n
    unfold F G
    rw [show X i + X i - n - X i = X i - n by omega]
  have h₂ : ∑ n ∈ S, (D.diff n)^2 = ∑ n ∈ S, (D.mass n)^2 := by
    simp only [hd, hm, sq, sum_mul_sum]
    rw [sum_comm, sum_comm (s := S)]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm, sum_comm (s := S)]
    refine sum_congr rfl fun k _ => reflect_sum (X i + X k)
      (fun n h => hf i hi n (left_ne_zero_of_mul h))
      (fun n h => hg i hi n (left_ne_zero_of_mul h)) ?_
    intro n
    unfold F G
    rw [show X i + X k - n - X i = X k - n by omega,
        show X i + X k - n - X k = X i - n by omega]
    ring
  refine ⟨S, mem_insert_self .., ?_⟩
  rw [sum_sub_distrib, h₂, h₁, ← sum_sub_distrib]
  apply sum_eq_zero
  intro n _
  have h : D.mass n = 0 ∨ D.mass n = 1 := D.flat n
  rcases h with h | h <;> simp [h]

end Letac.One
