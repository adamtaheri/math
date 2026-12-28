import Bridge.Setup

/-! # A single conditional-law identity determines the tilt
This calculation from Frontier.Inverse drops the hypothesis about the limit
of iterated generating functions. That limit follows from the forward theorem. -/
noncomputable section
namespace «GL».Law
open Finset
open scoped Classical
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [Nonempty I] [Nonempty J]

omit [Nonempty I] in
theorem represent_from_identity {L : Law I J} {C : I → (I → ℕ) → ℝ}
    (hprob : ∀ i, HasSum (C i) 1) (hdiff : C ≠ L.counts)
    (a : I → ℝ) (ha : ∀ i, 0 < a i ∧ a i ≤ 1)
    (he : ∀ i n, C i n * (∏ k, a k ^ n k) / a i = L.counts i n) :
    ∃ q : I → ℝ, (∀ i, 1 < q i) ∧ L.pgf q = q ∧ C = countMass (L.death q) (L.wordMass q) := by
  let q (i : I) := (a i)⁻¹
  have hq (i : I) : 1 ≤ q i := (one_le_inv₀ (ha i).1).mpr (ha i).2
  have hrep : C = countMass (L.death q) (L.wordMass q) := by
    funext i n
    have hp : 0 < ∏ k, a k ^ n k := prod_pos fun k _ => pow_pos (ha k).1 _
    have hm : (∏ k, q k ^ n k) = (∏ k, a k ^ n k)⁻¹ := by
      simp only [q, inv_pow, prod_inv_distrib]
    rw [countMass_tilt, hm, ← show C i n * (∏ k, a k ^ n k) / a i =
        countMass (fun _ => L.b) L.p i n from he i n]
    have h₁ := hp.ne'
    have h₂ := (ha i).1.ne'
    unfold q
    field_simp
  have hf : L.pgf q = q := by
    funext i
    have hn := (hprob i).tsum_eq
    rw [hrep, tsum_eq_sum (countMass_outside _ _ _), countMass_total] at hn
    have hd : L.pgf q i / q i = 1 := by
      simpa only [pgf, death, wordMass, div_eq_mul_inv, ← sum_mul, ← add_mul] using hn
    exact (div_eq_one_iff_eq (zero_lt_one.trans_le (hq i)).ne').mp hd
  have hex : ∃ k, 1 < q k := by
    by_contra! ht
    have h1 : q = fun _ => 1 := funext fun k => (ht k).antisymm (hq k)
    apply hdiff
    rw [hrep, h1]
    funext i n
    simp [countMass_tilt, counts]
  obtain ⟨k, hk⟩ := hex
  refine ⟨q, fun i => ?_, hf, hrep⟩
  have hw (w : J → I) : 1 ≤ monomial q w := by
    simpa [monomial] using prod_le_prod (s := univ) (f := fun _ : J => (1:ℝ))
      (g := fun j => q (w j)) (fun _ _ => zero_le_one) (fun _ _ => hq _)
  have hk' : 1 < monomial q (fun _ : J => k) := by
    simpa [monomial] using prod_lt_prod_of_nonempty (s := univ) (f := fun _ : J => (1:ℝ))
      (g := fun _ => q k) (fun _ _ => zero_lt_one) (fun _ _ => hk) univ_nonempty
  calc
    1 = L.b + ∑ w, L.p i w := (L.prob i).symm
    _ < L.pgf q i := add_lt_add_left
      (sum_lt_sum (fun w _ => le_mul_of_one_le_right (L.pos i w).le (hw w))
        ⟨fun _ => k, mem_univ _, lt_mul_of_one_lt_right (L.pos i _) hk'⟩) _
    _ = q i := congrFun hf i
end «GL».Law
