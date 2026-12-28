import Cover
open Finset Complex Filter
noncomputable section
namespace Sq

def Ready (P V : Finset ℂ) (L : Finset Pair) (f : ℂ → Pair) (k : ℕ) (r : ℝ) :=
  V ⊆ P ∧ L.card ≤ k ∧ labels P V L f ∧
    (V.card:ℝ) + r * (∑ i ∈ range k, (1 / ((i:ℝ)+1))) ≤ P.card

theorem advance {P V : Finset ℂ} {L : Finset Pair} {f : ℂ → Pair} {k : ℕ} {r : ℝ}
    (hr : Ready P V L f k r) (M : Pair) (hn : M.1 ≠ 0)
    (h : r / ((k:ℝ)+1) < cap V M) :
    ∃ V' L' f', Ready P V' L' f' (k+1) r := by
  let S := V.filter (lies M)
  let g (z : ℂ) := if z ∈ S then M else f z
  obtain ⟨sub,kl,lab,be⟩ := hr
  refine ⟨V \ S,insert M L,g, (sdiff_subset.trans sub),?_,?_,?_⟩
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ kl)
  · intro z hz hnot
    by_cases hs : z ∈ S
    · simp only [g, if_pos hs]
      exact ⟨mem_insert_self ..,hn,(mem_filter.mp hs).2⟩
    · simp only [g, if_neg hs]
      obtain ⟨h1,h2⟩ := lab z hz (fun t => hnot (mem_sdiff.mpr ⟨t,hs⟩))
      exact ⟨mem_insert_of_mem h1,h2⟩
  · have hsum : ((V \ S).card:ℝ) + S.card = V.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (show S ⊆ V from filter_subset _ _)
    change r / ((k:ℝ)+1) < S.card at h
    rw [sum_range_succ,mul_add,← mul_div_assoc,mul_one]
    linarith

theorem greedy (t : ℝ) (ht : 0 < t) :
    ∃ K : ℕ, ∀ P : Finset ℂ, 0 < P.card →
    ∃ (V : Finset ℂ) (L : Finset Pair) (f : ℂ → Pair) (l : ℕ), V ⊆ P ∧ L.card ≤ K ∧ labels P V L f ∧
      (∀ M : Pair, M.1 ≠ 0 → cap V M ≤ l) ∧
      ((L.card:ℝ)+1) * l ≤ t * P.card := by
  obtain ⟨K,hK⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (1/t))).exists
  refine ⟨K,?_⟩
  intro P hp
  by_contra bad
  have chain (k : ℕ) (hk : k ≤ K) :
      ∃ V L f, Ready P V L f k (t*P.card) := by
    induction k with
    | zero =>
      exact ⟨P,∅,fun _ => (0,0),by simp [Ready,labels]⟩
    | succ k ih =>
      obtain ⟨V,L,f,hr⟩ := ih (by omega)
      by_cases hh : ∀ M : Pair, M.1 ≠ 0 → (cap V M:ℝ) ≤ t*P.card / ((k:ℝ)+1)
      · let l : ℕ := ⌊t*P.card / ((k:ℝ)+1)⌋₊
        exfalso
        apply bad
        refine ⟨V,L,f,l,hr.1,(hr.2.1.trans (by omega)),hr.2.2.1,
          fun M h => Nat.le_floor (hh M h),?_⟩
        calc
          _ ≤ ((k:ℝ)+1)*l := by gcongr; exact hr.2.1
          _ ≤ _ := by
            rw [mul_comm]
            apply (le_div_iff₀ (by positivity : (0:ℝ) < (k:ℝ)+1)).mp
            exact Nat.floor_le (by positivity)
      · push Not at hh
        obtain ⟨M,h1,h2⟩ := hh
        exact advance hr M h1 h2
  obtain ⟨V,L,f,hr⟩ := chain K le_rfl
  have hn : 0 < (P.card : ℝ) := by exact_mod_cast hp
  have lt := (div_lt_iff₀ ht).mp hK
  have hh := mul_lt_mul_of_pos_left lt hn
  have hv : 0 ≤ (V.card:ℝ) := by positivity
  linarith [hr.2.2.2]
end Sq
