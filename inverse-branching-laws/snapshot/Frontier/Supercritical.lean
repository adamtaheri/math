import Frontier.Conjugate

/-! # Passing from ordered families to labelled counts -/
noncomputable section
namespace «GL».Law
open Finset
open scoped Classical
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

/-- Ordered words give the usual generating monomials in terms of child counts. -/
theorem monomial_count (x : I → ℝ) (w : J → I) :
    monomial x w = ∏ i, x i ^ count w i := by
  simp only [count, ← prod_pow_eq_pow_sum]
  rw [prod_comm]
  apply prod_congr rfl
  intro j _
  simp

/-! ## Offspring counts, including the childless outcome -/

/-- The possible count vectors after forgetting the order of the slots. -/
def countSupport (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] : Finset (I → ℕ) :=
  insert 0 ((univ : Finset (J → I)).image count)

/-- The probability of any given offspring vector, summed over orderings. -/
def countMass (δ : I → ℝ) (p : I → (J → I) → ℝ) (i : I) (n : I → ℕ) : ℝ :=
  (if n = 0 then δ i else 0) + ∑ w with count w = n, p i w

theorem countMass_pgf (δ : I → ℝ) (p : I → (J → I) → ℝ) (x : I → ℝ) (i : I) :
    ∑ n ∈ countSupport I J, countMass δ p i n * ∏ k, x k ^ n k =
      offspringPGF δ p x i := by
  have hm : ∀ w ∈ (univ : Finset (J → I)), count w ∈ countSupport I J :=
    fun w hw => mem_insert_of_mem (mem_image_of_mem count hw)
  simp only [countMass, add_mul, sum_add_distrib, offspringPGF]
  congr 1
  · simp [ite_mul, countSupport]
  · rw [← sum_fiberwise_of_maps_to hm (fun w => p i w * monomial x w)]
    apply sum_congr rfl
    intro n _
    rw [sum_mul]
    apply sum_congr rfl
    intro w hw
    rw [monomial_count, (mem_filter.mp hw).2]

theorem countMass_total (δ : I → ℝ) (p : I → (J → I) → ℝ) (i : I) :
    ∑ n ∈ countSupport I J, countMass δ p i n = δ i + ∑ w, p i w := by
  simpa [offspringPGF, monomial] using countMass_pgf δ p (fun _ => 1) i

theorem countMass_zero (δ : I → ℝ) (p : I → (J → I) → ℝ) [Nonempty J] (i : I) :
    countMass δ p i 0 = δ i := by
  have hn (w : J → I) : count w ≠ 0 := by
    intro he
    have ht := sum_count w
    rw [he] at ht
    simp at ht
    exact Fintype.card_ne_zero ht.symm
  simp [countMass, hn]

/-- The inverse tilt in terms of the unordered offspring vector. -/
theorem countMass_tilt (L : Law I J) (q : I → ℝ) (i : I) (n : I → ℕ) :
    countMass (L.death q) (L.wordMass q) i n =
      countMass (fun _ => L.b) L.p i n * (∏ k, q k ^ n k) / q i := by
  simp only [countMass, add_mul, add_div]
  congr 1
  · by_cases h : n = 0
    · subst n; simp [death]
    · simp [h]
  · simp only [div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro w hw
    rw [wordMass, monomial_count, (mem_filter.mp hw).2, div_eq_mul_inv]

/-- The conditional offspring probabilities agree for every vector of counts. -/
theorem Conjugate.condition_count {L : Law I J} {δ a : I → ℝ}
    {p : I → (J → I) → ℝ} (H : L.Conjugate δ p a) (i : I) (n : I → ℕ) :
    countMass δ p i n * (∏ k, a k ^ n k) / a i =
      countMass (fun _ => L.b) L.p i n := by
  simp only [countMass, add_mul, add_div]
  congr 1
  · by_cases h : n = 0
    · subst n; simpa using H.condition_death i
    · simp [h]
  · simp only [div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro w hw
    rw [← (mem_filter.mp hw).2, ← monomial_count, ← div_eq_mul_inv, H.condition_word]


theorem countMass_nonneg {δ : I → ℝ} {p : I → (J → I) → ℝ}
    (hd : ∀ i, 0 < δ i) (hp : ∀ i w, 0 < p i w) (i : I) (n : I → ℕ) :
    0 ≤ countMass δ p i n := by
  apply add_nonneg
  · split
    · exact (hd i).le
    · exact le_rfl
  · exact sum_nonneg fun w _ => (hp i w).le

theorem countMass_outside (δ : I → ℝ) (p : I → (J → I) → ℝ) (i : I) (n : I → ℕ)
    (hn : n ∉ countSupport I J) : countMass δ p i n = 0 := by
  have hn0 : n ≠ 0 := fun h => hn (h ▸ mem_insert_self _ _)
  have hnw (w : J → I) : count w ≠ n := fun h =>
    hn (mem_insert_of_mem (mem_image.mpr ⟨w, mem_univ _, h⟩))
  simp [countMass, hn0, hnw]

/-- Distinct parameters still give distinct offspring laws after forgetting the slots. -/
theorem countMass_injective [Nonempty J] (L : Law I J) :
    Function.Injective (fun q => countMass (L.death q) (L.wordMass q)) := by
  intro q r he
  apply L.death_injective
  funext i
  simpa only [countMass_zero] using congrFun (congrFun he i) 0

end «GL».Law
