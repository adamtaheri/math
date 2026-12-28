import Lin.Defs

/-! # The matroid intersection theorem (for rank functions) -/

open Finset

namespace Lin

section
variable {Z : Type*} [DecidableEq Z]

theorem RankFn.nonneg (ρ : RankFn Z) (A : Finset Z) : 0 ≤ ρ.r A := by
  have := ρ.mono (empty_subset A); rw [ρ.empty] at this; exact this

theorem RankFn.insert_le (ρ : RankFn Z) (e : Z) (A : Finset Z) : ρ.r (insert e A) ≤ ρ.r {e} + ρ.r A := by
  have h := ρ.submod {e} A
  have h0 := ρ.nonneg ({e} ∩ A)
  rw [← insert_eq] at h; linarith

/-- Contraction of one element. -/
def RankFn.contract (ρ : RankFn Z) (e : Z) : RankFn Z where
  r A := ρ.r (insert e A) - ρ.r {e}
  empty := by simp
  mono h := by have := ρ.mono (insert_subset_insert e h); linarith
  submod A B := by
    have := ρ.submod (insert e A) (insert e B)
    rw [← insert_inter_distrib, ← insert_union_distrib] at this; linarith
  single f := by have := ρ.insert_le e {f}; have := ρ.single f; linarith

theorem RankFn.contract_r (ρ : RankFn Z) (e : Z) (A : Finset Z) :
    (ρ.contract e).r A = ρ.r (insert e A) - ρ.r {e} := rfl

theorem RankFn.indep_insert (ρ : RankFn Z) {e : Z} (he : ρ.r {e} = 1) {F : Finset Z}
    (hF : (ρ.contract e).Indep F) : ρ.Indep (insert e F) := by
  intro A
  have h := hF A
  rw [ρ.contract_r, he] at h
  by_cases hA : e ∈ A
  · rw [insert_eq_of_mem hA] at h
    rw [insert_inter_of_mem hA]
    have : ((insert e (F ∩ A)).card : ℤ) ≤ (F ∩ A).card + 1 := by exact_mod_cast card_insert_le _ _
    linarith
  · rw [insert_inter_of_notMem hA]
    have := ρ.insert_le e A
    linarith

theorem RankFn.zero_of_single (ρ : RankFn Z) (A : Finset Z) (h : ∀ e ∈ A, ρ.r {e} = 0) : ρ.r A = 0 := by
  induction A using Finset.induction_on with
  | empty => exact ρ.empty
  | insert e A _ ih =>
    have h1 := ρ.insert_le e A
    have h2 := ih fun f hf => h f (mem_insert_of_mem hf)
    have h3 := h e (mem_insert_self _ _)
    have h4 := ρ.nonneg (insert e A)
    linarith

theorem RankFn.indep_empty (ρ : RankFn Z) : ρ.Indep ∅ := by
  intro A; simpa using ρ.nonneg A

theorem matroid_intersection_aux (S : Finset Z) : ∀ (ρ₁ ρ₂ : RankFn Z) (m : ℕ),
    (∀ A ⊆ S, (m : ℤ) ≤ ρ₁.r A + ρ₂.r (S \ A)) →
    ∃ F ⊆ S, F.card = m ∧ ρ₁.Indep F ∧ ρ₂.Indep F := by
  induction S using Finset.strongInduction with
  | H S ih =>
  intro ρ₁ ρ₂ m h
  rcases m with _ | m
  · exact ⟨∅, empty_subset _, rfl, ρ₁.indep_empty, ρ₂.indep_empty⟩
  by_cases hex : ∃ e ∈ S, ρ₁.r {e} = 1 ∧ ρ₂.r {e} = 1
  · obtain ⟨e, heS, h1, h2⟩ := hex
    have hss : S.erase e ⊂ S := erase_ssubset heS
    by_cases hd : ∀ A ⊆ S.erase e, ((m + 1 : ℕ) : ℤ) ≤ ρ₁.r A + ρ₂.r (S.erase e \ A)
    · obtain ⟨F, hF, h⟩ := ih _ hss ρ₁ ρ₂ (m + 1) hd
      exact ⟨F, hF.trans hss.1, h⟩
    by_cases hc : ∀ A ⊆ S.erase e, (m : ℤ) ≤ (ρ₁.contract e).r A + (ρ₂.contract e).r (S.erase e \ A)
    · obtain ⟨F, hF, hm, hi1, hi2⟩ := ih _ hss (ρ₁.contract e) (ρ₂.contract e) m hc
      refine ⟨insert e F, insert_subset heS (hF.trans hss.1), ?_, ρ₁.indep_insert h1 hi1, ρ₂.indep_insert h2 hi2⟩
      rw [card_insert_of_notMem (fun h => by simpa using hF h), hm]
    exfalso
    push Not at hd hc
    obtain ⟨A, hA, hA'⟩ := hd
    obtain ⟨B, hB, hB'⟩ := hc
    rw [ρ₁.contract_r, ρ₂.contract_r, h1, h2] at hB'
    have heA : e ∉ A := fun h => by simpa using hA h
    have heB : e ∉ B := fun h => by simpa using hB h
    have hAS := hA.trans hss.1
    have hBS := hB.trans hss.1
    have s1 := ρ₁.submod A (insert e B)
    have s2 := ρ₂.submod (S.erase e \ A) (insert e (S.erase e \ B))
    have e1 : A ∩ insert e B = A ∩ B := inter_insert_of_notMem heA
    have e2 : (S.erase e \ A) ∩ insert e (S.erase e \ B) = S \ (A ∪ insert e B) := by
      ext z; simp only [mem_inter, mem_sdiff, mem_erase, mem_insert, mem_union]; tauto
    have e3 : (S.erase e \ A) ∪ insert e (S.erase e \ B) = S \ (A ∩ B) := by
      ext z; simp only [mem_inter, mem_sdiff, mem_erase, mem_insert, mem_union]
      by_cases hz : z = e
      · subst hz; tauto
      · tauto
    rw [e1] at s1
    rw [e2, e3] at s2
    have t1 := h (A ∩ B) (inter_subset_left.trans hAS)
    have t2 := h (A ∪ insert e B) (union_subset hAS (insert_subset heS hBS))
    push_cast at *
    linarith
  · exfalso
    push Not at hex
    have h0 := h (S.filter fun e => ρ₁.r {e} = 0) (filter_subset _ _)
    rw [ρ₁.zero_of_single _ (fun e he => (mem_filter.1 he).2), ρ₂.zero_of_single] at h0
    · push_cast at h0; linarith
    · intro e he
      simp only [mem_sdiff, mem_filter, not_and] at he
      have a1 := he.2 he.1
      have a2 := hex e he.1
      have := ρ₁.single e; have := ρ₁.nonneg {e}
      have := ρ₂.single e; have := ρ₂.nonneg {e}
      have := a2 (by omega)
      omega

end

/-- **Edmonds' matroid intersection theorem**, the direction needed here. -/
theorem matroid_intersection {Z : Type*} [Fintype Z] [DecidableEq Z] (ρ₁ ρ₂ : RankFn Z) (m : ℕ)
    (h : ∀ A : Finset Z, (m : ℤ) ≤ ρ₁.r A + ρ₂.r Aᶜ) :
    ∃ F : Finset Z, F.card = m ∧ ρ₁.Indep F ∧ ρ₂.Indep F := by
  obtain ⟨F, -, hF⟩ := matroid_intersection_aux univ ρ₁ ρ₂ m
    (fun A _ => by rw [← compl_eq_univ_sdiff]; exact h A)
  exact ⟨F, hF⟩

end Lin
