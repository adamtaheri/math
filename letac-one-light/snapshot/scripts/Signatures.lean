import Letac
open Finset Polynomial
open Letac

/-! Independent check of both public signatures. The probability statement
expands the joint masses, exact sumset and uniformity in the hypotheses.
The polynomial statement uses no project-specific definitions. -/
namespace OneLightCheck

theorem probabilities (S T : Finset ℤ) (p q : ℤ → ℝ)
    (hp : ∀ i ∈ S, 0 < p i) (hq : ∀ i ∈ T, 0 < q i)
    (hp' : ∀ i ∉ S, p i = 0) (hq' : ∀ i ∉ T, q i = 0)
    (p1 : ∑ i ∈ S, p i = 1) (q1 : ∑ i ∈ T, q i = 1)
    (hx : ∀ i ∈ S, ∀ j ∈ S, (∃ k ∈ S, p i < p k) → (∃ k ∈ S, p j < p k) → i = j)
    (sums : Finset ℤ) (hsums : sums = (S ×ˢ T).image fun z => z.1 + z.2)
    (hu : ∀ i, (∑ t ∈ S ×ˢ T, if t.1 + t.2 = i then p t.1 * q t.2 else 0) =
        if i ∈ sums then 1 / (sums.card : ℝ) else 0) :
    (∀ i, p i = if i ∈ S then 1 / (S.card : ℝ) else 0) ∧
    (∀ i, q i = if i ∈ T then 1 / (T.card : ℝ) else 0) := by
  subst sums
  let P : FinitePMF := ⟨S,p,hp,hp',p1⟩
  let Q : FinitePMF := ⟨T,q,hq,hq',q1⟩
  have h : FinitePMF.Independent P Q (fun i j => p i * q j) := fun _ _ => rfl
  have drop (i : ℤ) (hi : i ∈ S) (hn : i ∉ P.toDie.maxima) : ∃ k ∈ S, p i < p k := by
    by_contra! he
    exact hn (mem_filter.mpr ⟨hi,he⟩)
  exact h.uniform_of_at_most_one hu fun i hi j hj a b => hx i hi j hj (drop i hi a) (drop j hj b)

theorem polynomials (U : Finset ℕ) (hu : U.Nonempty) (t : ℕ) (ht : t ∉ U)
    (a : ℝ) (ha : 0 < a) (hs : a < 1) (B : ℝ[X]) (hne : B ≠ 0) (hpos : ∀ n, 0 ≤ B.coeff n)
    (h : ∀ n : ℕ, (((∑ i ∈ U, X^i) + C a*X^t)*B).coeff n = 0 ∨
                   (((∑ i ∈ U, X^i) + C a*X^t)*B).coeff n = 1) : False := by
  obtain ⟨n,hn⟩ := one_light_obstruction U hu t ht a ha hs B hne hpos
  exact hn (h n)

#print axioms probabilities
#print axioms polynomials
end OneLightCheck
