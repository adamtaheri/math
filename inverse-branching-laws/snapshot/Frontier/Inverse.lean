import Frontier.Supercritical

/-! # Every inverse law on offspring counts arises from a fixed point

An inverse candidate can assign probabilities to any offspring vector.
The conditioning identity forces the support of the original law.
-/
noncomputable section
namespace «GL».Law
open Filter Finset Topology
open scoped Classical
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

/-- The probability generating function on all nonnegative integer count vectors. -/
def countPGF (C : I → (I → ℕ) → ℝ) (x : I → ℝ) (i : I) : ℝ :=
  ∑' n, C i n * ∏ j, x j ^ n j

/-- The offspring law obtained by forgetting the order of a nonempty outcome. -/
def counts (L : Law I J) := countMass (fun _ => L.b) L.p

/-- All probability laws on offspring counts different from the original,
with positive extinction probabilities and the specified conditional law. -/
structure CountConjugate (L : Law I J) (C : I → (I → ℕ) → ℝ) : Prop where
  nonneg : ∀ i n, 0 ≤ C i n
  prob : ∀ i, HasSum (C i) 1
  different : C ≠ L.counts
  extinction : ∃ a : I → ℝ, (∀ i, 0 < a i ∧ a i ≤ 1) ∧
    Tendsto (fun t : ℕ => (countPGF C)^[t] 0) atTop (𝓝 a) ∧
    ∀ i n, C i n * (∏ k, a k ^ n k) / a i = L.counts i n

theorem countPGF_countMass (δ : I → ℝ) (p : I → (J → I) → ℝ) :
    countPGF (countMass δ p) = offspringPGF δ p := by
  funext x i
  unfold countPGF
  rw [tsum_eq_sum (s := countSupport I J) (fun n hn => by
    rw [countMass_outside δ p i n hn, zero_mul])]
  exact countMass_pgf δ p x i

theorem Conjugate.toCount [Nonempty I] [Nonempty J] {L : Law I J}
    {δ a : I → ℝ} {p : I → (J → I) → ℝ} (H : L.Conjugate δ p a) :
    L.CountConjugate (countMass δ p) := by
  refine ⟨countMass_nonneg H.death_pos H.word_pos, ?_, ?_,
    a, fun i => ⟨(H.interior i).1, (H.interior i).2.le⟩, ?_, H.condition_count⟩
  · intro i
    rw [← H.prob i, ← countMass_total]
    exact hasSum_sum_of_ne_finset_zero (countMass_outside δ p i)
  · obtain ⟨i⟩ := ‹Nonempty I›
    intro he
    have hd := congrFun (congrFun he i) 0
    simp only [counts, countMass_zero] at hd
    have hb := (div_eq_iff (H.interior i).1.ne').mp (H.condition_death i)
    exact (mul_lt_of_lt_one_right L.bpos (H.interior i).2).ne (hb.symm.trans hd)
  · rw [countPGF_countMass]
    exact H.extinction

theorem CountConjugate.represent [Nonempty J] {L : Law I J} {C : I → (I → ℕ) → ℝ}
    (H : L.CountConjugate C) :
    ∃ q : I → ℝ, (∀ i, 1 < q i) ∧ L.pgf q = q ∧ C = countMass (L.death q) (L.wordMass q) := by
  obtain ⟨a, ha, _, he⟩ := H.extinction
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
    have hn := (H.prob i).tsum_eq
    rw [hrep, tsum_eq_sum (countMass_outside _ _ _), countMass_total] at hn
    have hd : L.pgf q i / q i = 1 := by
      simpa only [pgf, death, wordMass, div_eq_mul_inv, ← sum_mul, ← add_mul] using hn
    exact (div_eq_one_iff_eq (zero_lt_one.trans_le (hq i)).ne').mp hd
  have hex : ∃ k, 1 < q k := by
    by_contra! ht
    have h1 : q = fun _ => 1 := funext fun k => (ht k).antisymm (hq k)
    apply H.different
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

/-- The fixed points parametrize exactly the distinct inverse offspring laws. -/
def inverseEquiv [Nonempty I] [Nonempty J] (L : Law I J)
    (h : (Fintype.card J : ℝ) * (1 - L.b) < 1) :
    {q : I → ℝ // (∀ i, 1 < q i) ∧ L.pgf q = q} ≃
    {C : I → (I → ℕ) → ℝ // L.CountConjugate C} :=
  Equiv.ofBijective (fun q => ⟨_, (L.conjugate h q.property.1 q.property.2).toCount⟩)
    ⟨fun {_ _} he => Subtype.ext (L.countMass_injective (congrArg Subtype.val he)), by
      intro C
      obtain ⟨q, hq, hf, he⟩ := C.property.represent
      exact ⟨⟨q, hq, hf⟩, Subtype.ext he.symm⟩⟩

end «GL».Law
