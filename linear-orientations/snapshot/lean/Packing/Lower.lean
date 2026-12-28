import Packing.Conn
import Packing.Tree

/-! # Lower bound for the number of kept half-edges, from connectivity -/

open Finset

namespace Packing

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem low_mem_I {T : Hier V} {N : ℕ} {v : V} : v ∈ T.I N ↔ ∀ A ∈ T.P N, v ∉ A := by
  unfold Hier.I iso inside
  simp

theorem low_mem_R {T : Hier V} {N : ℕ} {v : V} :
    v ∈ T.R N ↔ v ∉ T.I N ∧ (2 ≤ ((T.P N).filter fun D => v ∈ D).card ∨ T.Drops N univ v) := by
  classical
  unfold Hier.R
  simp only [mem_filter, mem_univ, true_and]

theorem low_mem_special {T : Hier V} {N : ℕ} {v : V} : v ∈ T.special N ↔ v ∉ T.I N ∧ T.Drops N univ v := by
  classical
  unfold Hier.special
  simp only [mem_filter, mem_univ, true_and]

theorem low_mem_kept {G : SimpleGraph V} {K : Finset (Finset V)} {R : Finset V} {S : Finset (V × Finset V)} {e : V × V} :
    e ∈ kept G K R S ↔ (G.Adj e.1 e.2 ∧ ¬ ∃ D ∈ K, e.1 ∈ D ∧ e.2 ∈ D) ∧ e.1 ∉ R ∧ ¬ ∃ s ∈ S, s.1 = e.2 ∧ e.1 ∈ s.2 := by
  classical
  unfold kept Eo
  simp only [mem_filter, mem_univ, true_and]

/-- A vertex outside `R` lies in at most one chunk. -/
theorem low_unique {T : Hier V} {N : ℕ} {v : V} (hv : v ∉ T.R N) {A A' : Finset V} (hA : A ∈ T.P N) (hA' : A' ∈ T.P N)
    (h : v ∈ A) (h' : v ∈ A') : A = A' := by
  by_contra hne
  refine hv (low_mem_R.2 ⟨fun hI => low_mem_I.1 hI A hA h, Or.inl ?_⟩)
  have : ({A, A'} : Finset (Finset V)) ⊆ (T.P N).filter fun D => v ∈ D := by
    intro D hD
    rcases mem_insert.1 hD with rfl | hD
    · exact mem_filter.2 ⟨hA, h⟩
    · rw [mem_singleton.1 hD]; exact mem_filter.2 ⟨hA', h'⟩
  have := card_le_card this
  rwa [card_pair hne] at this

/-- A chunk sharing two vertices with a member of an earlier family is inside it. -/
theorem low_chunk_subset {T : Hier V} {N i : ℕ} (hi : i ≤ N) {A D : Finset V} (hA : A ∈ T.P N) (hD : D ∈ T.P i) {u v : V}
    (huv : u ≠ v) (h1 : u ∈ A) (h2 : v ∈ A) (h3 : u ∈ D) (h4 : v ∈ D) : A ⊆ D := by
  obtain ⟨X, hX, hAX⟩ := T.refine_le hi A hA
  have := (T.forest i).eq_of_mem hX hD huv (hAX h1) (hAX h2) h3 h4
  exact this ▸ hAX

open Classical in
theorem low_chunk (T : Hier V) {N : ℕ} (hN : 1 ≤ N) (h1 : univ ∉ T.P 1) (G : SimpleGraph V) {k l : ℕ} (hG : IsKConnected G k)
    (hcard : ∀ D ∈ T.P N, 2 * l + 1 ≤ D.card) (S : Finset (V × Finset V))
    (hS : ∀ s ∈ S, s.1 ∈ T.I N ∧ ∃ i < N, s.2 ∈ T.P (i + 1)) (hsD : ∀ s ∈ S, s.1 ∈ s.2) {A : Finset V} (hA : A ∈ T.P N) :
    k ≤ ((kept G (T.P N) (T.R N) S).filter fun e => e.1 ∈ A \ T.R N).card + (A ∩ T.R N).card +
      (if A ⊆ T.R N then k - (2 * l + 1) else 0) +
      (S.filter fun s => A ⊆ s.2).card + (S.filter fun s => ¬ A ⊆ s.2 ∧ ((A \ T.R N) ∩ s.2).Nonempty).card := by
  rcases (A \ T.R N).eq_empty_or_nonempty with he | hne
  · have h2 := hcard A hA
    have h3 := sdiff_eq_empty_iff_subset.1 he
    rw [inter_eq_left.2 h3, ite_eq_left h3]
    omega
  set X : Finset V := (S.filter fun s => A ⊆ s.2).image Prod.fst with hX
  have hXc : X.card ≤ (S.filter fun s => A ⊆ s.2).card := card_image_le
  have hXA : Disjoint X A := by
    rw [disjoint_left]
    intro x hx hxA
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    exact low_mem_I.1 (hS s (mem_filter.1 hs).1).1 A hA hxA
  have h2A := (T.forest N).1 A hA
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (show 1 < A.card by omega)
  have hTne : (univ \ (A ∪ X)).Nonempty := by
    obtain ⟨X1, hX1, hAX1⟩ := T.refine_le hN A hA
    have hne1 : ∃ y, y ∉ X1 := by
      by_contra hc
      push Not at hc
      exact h1 (eq_univ_of_forall hc ▸ hX1)
    obtain ⟨y, hy⟩ := hne1
    refine ⟨y, ?_⟩
    rw [mem_sdiff, mem_union]
    refine ⟨mem_univ _, ?_⟩
    rintro (h | h)
    · exact hy (hAX1 h)
    · obtain ⟨s, hs, rfl⟩ := mem_image.1 h
      obtain ⟨hsS, hAs⟩ := mem_filter.1 hs
      obtain ⟨_, i, hi, hD⟩ := hS s hsS
      obtain ⟨X2, hX2, hDX2⟩ := T.refine_le (show 1 ≤ i + 1 by omega) _ hD
      have h12 := (T.forest 1).eq_of_mem hX1 hX2 huv (hAX1 hu) (hAX1 hv) (hDX2 (hAs hu)) (hDX2 (hAs hv))
      exact hy (h12 ▸ hDX2 (hsD s hsS))
  have hcut := hG.cut (S := A \ T.R N) (T := univ \ (A ∪ X)) (W := (A ∩ T.R N) ∪ X) hne hTne
    (by
      rw [disjoint_left]
      intro x hx hx'
      exact (mem_sdiff.1 hx').2 (mem_union_left _ (mem_sdiff.1 hx).1))
    (by
      rw [disjoint_left]
      intro x hx hx'
      rcases mem_union.1 hx' with h | h
      · exact (mem_sdiff.1 hx).2 (mem_inter.1 h).2
      · exact disjoint_left.1 hXA h (mem_sdiff.1 hx).1)
    (by
      rw [disjoint_left]
      intro x hx hx'
      rcases mem_union.1 hx' with h | h
      · exact (mem_sdiff.1 hx).2 (mem_union_left _ (mem_inter.1 h).1)
      · exact (mem_sdiff.1 hx).2 (mem_union_right _ h))
    (by
      ext x
      simp only [mem_union, mem_sdiff, mem_inter, mem_univ, true_and, iff_true]
      tauto)
  have hW := card_union_le (A ∩ T.R N) X
  set E := ((A \ T.R N) ×ˢ (univ \ (A ∪ X))).filter fun e => G.Adj e.1 e.2 with hE
  have hsplit := card_filter_add_card_filter_not (s := E) (fun e => e ∈ kept G (T.P N) (T.R N) S)
  have hE1 : (E.filter fun e => e ∈ kept G (T.P N) (T.R N) S).card ≤
      ((kept G (T.P N) (T.R N) S).filter fun e => e.1 ∈ A \ T.R N).card := by
    refine card_le_card fun e he => ?_
    rw [mem_filter, hE, mem_filter, mem_product] at he
    exact mem_filter.2 ⟨he.2, he.1.1.1⟩
  have hex : ∀ e ∈ E.filter (fun e => e ∉ kept G (T.P N) (T.R N) S), ∃ s ∈ S, s.1 = e.2 ∧ e.1 ∈ s.2 := by
    intro e he
    rw [mem_filter, hE, mem_filter, mem_product, mem_sdiff, mem_sdiff, mem_union] at he
    obtain ⟨⟨⟨⟨h1, h2⟩, _, h3⟩, h4⟩, h5⟩ := he
    by_contra hno
    refine h5 (low_mem_kept.2 ⟨⟨h4, ?_⟩, h2, hno⟩)
    rintro ⟨D, hD, h6, h7⟩
    exact h3 (Or.inl (low_unique h2 hD hA h6 h1 ▸ h7))
  have : Nonempty (V × Finset V) := ⟨(u, A)⟩
  choose! f hf using hex
  have hE2 : (E.filter fun e => e ∉ kept G (T.P N) (T.R N) S).card ≤
      (S.filter fun s => ¬ A ⊆ s.2 ∧ ((A \ T.R N) ∩ s.2).Nonempty).card := by
    have hns : ∀ e ∈ E.filter (fun e => e ∉ kept G (T.P N) (T.R N) S), ¬ A ⊆ (f e).2 := by
      intro e he hAs
      obtain ⟨g1, g2, g3⟩ := hf e he
      rw [mem_filter, hE, mem_filter, mem_product, mem_sdiff, mem_sdiff, mem_union] at he
      exact he.1.1.2.2 (Or.inr (mem_image.2 ⟨f e, mem_filter.2 ⟨g1, hAs⟩, g2⟩))
    refine card_le_card_of_injOn f ?_ ?_
    · intro e he
      have he := mem_coe.1 he
      obtain ⟨g1, g2, g3⟩ := hf e he
      refine mem_coe.2 (mem_filter.2 ⟨g1, hns e he, e.1, mem_inter.2 ⟨?_, g3⟩⟩)
      rw [mem_filter, hE, mem_filter, mem_product] at he
      exact he.1.1.1
    · intro e he e' he' hee
      have he := mem_coe.1 he
      have he' := mem_coe.1 he'
      obtain ⟨g1, g2, g3⟩ := hf e he
      obtain ⟨g1', g2', g3'⟩ := hf e' he'
      have hn := hns e he
      rw [← hee] at g2' g3'
      refine Prod.ext ?_ (g2.symm.trans g2')
      by_contra hne'
      obtain ⟨_, i, hi, hD⟩ := hS _ g1
      rw [mem_filter, hE, mem_filter, mem_product, mem_sdiff] at he he'
      exact hn (low_chunk_subset (by omega) hA hD hne' he.1.1.1.1 he'.1.1.1.1 g3 g3')
  omega

open Classical in
theorem low_iso (T : Hier V) {N : ℕ} (G : SimpleGraph V) {k : ℕ} (hG : IsKConnected G k)
    (S : Finset (V × Finset V)) {x : V} (hx : x ∈ T.I N) :
    k ≤ ((kept G (T.P N) (T.R N) S).filter fun e => e.1 = x).card + (S.filter fun s => x ∈ s.2).card := by
  refine (hG.le_degree x).trans ?_
  have hsplit := card_filter_add_card_filter_not (s := univ.filter fun w => G.Adj x w)
    (fun w => (x, w) ∈ kept G (T.P N) (T.R N) S)
  have h1 : ((univ.filter fun w => G.Adj x w).filter fun w => (x, w) ∈ kept G (T.P N) (T.R N) S).card ≤
      ((kept G (T.P N) (T.R N) S).filter fun e => e.1 = x).card := by
    refine card_le_card_of_injOn (fun w => (x, w)) ?_ ?_
    · intro w hw
      exact mem_coe.2 (mem_filter.2 ⟨(mem_filter.1 (mem_coe.1 hw)).2, rfl⟩)
    · intro w _ w' _ h
      exact (Prod.ext_iff.1 h).2
  have h2 : ((univ.filter fun w => G.Adj x w).filter fun w => (x, w) ∉ kept G (T.P N) (T.R N) S).card ≤
      (S.filter fun s => x ∈ s.2).card := by
    refine (card_le_card (t := (S.filter fun s => x ∈ s.2).image Prod.fst) ?_).trans card_image_le
    intro w hw
    rw [mem_filter, mem_filter] at hw
    by_contra hno
    refine hw.2 (low_mem_kept.2 ⟨⟨hw.1.2, ?_⟩, fun hR => (low_mem_R.1 hR).1 hx, ?_⟩)
    · rintro ⟨D, hD, h, _⟩
      exact low_mem_I.1 hx D hD h
    · rintro ⟨s, hs, h3, h4⟩
      exact hno (mem_image.2 ⟨s, mem_filter.2 ⟨hs, h4⟩, h3⟩)
  omega

open Classical in
/-- Total loss caused by one pair `(x, D)`. -/
theorem low_loss (T : Hier V) {N : ℕ} (D : Finset V) :
    ((T.P N).filter fun A => A ⊆ D).card + ((T.P N).filter fun A => ¬ A ⊆ D ∧ ((A \ T.R N) ∩ D).Nonempty).card +
      ((T.I N).filter fun x => x ∈ D).card ≤ T.rho N D := by
  rcases isEmpty_or_nonempty V with hem | hem
  · have h1 : T.P N = ∅ := eq_empty_iff_forall_notMem.2 fun A hA => by
      have := (T.forest N).1 A hA
      rw [eq_empty_of_isEmpty A, card_empty] at this
      omega
    rw [h1, eq_empty_of_isEmpty (T.I N)]
    simp
  have hex : ∀ A ∈ (T.P N).filter (fun A => ¬ A ⊆ D ∧ ((A \ T.R N) ∩ D).Nonempty), ∃ v, v ∈ (A \ T.R N) ∩ D :=
    fun A hA => (mem_filter.1 hA).2.2
  choose! f hf using hex
  have h1 : ((T.P N).filter fun A => ¬ A ⊆ D ∧ ((A \ T.R N) ∩ D).Nonempty).card =
      (((T.P N).filter fun A => ¬ A ⊆ D ∧ ((A \ T.R N) ∩ D).Nonempty).image f).card := by
    refine (card_image_of_injOn ?_).symm
    intro A hA A' hA' h
    have h2 := hf A hA
    have h3 := hf A' hA'
    rw [← h] at h3
    rw [mem_inter, mem_sdiff] at h2 h3
    exact low_unique h2.1.2 (mem_filter.1 hA).1 (mem_filter.1 hA').1 h2.1.1 h3.1.1
  have h2 : Disjoint (((T.P N).filter fun A => ¬ A ⊆ D ∧ ((A \ T.R N) ∩ D).Nonempty).image f)
      ((T.I N).filter fun x => x ∈ D) := by
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hv
    have h2 := hf A hA
    rw [mem_inter, mem_sdiff] at h2
    exact low_mem_I.1 (mem_filter.1 hv').1 A (mem_filter.1 hA).1 h2.1.1
  have h3 : (((T.P N).filter fun A => ¬ A ⊆ D ∧ ((A \ T.R N) ∩ D).Nonempty).image f) ∪
      ((T.I N).filter fun x => x ∈ D) ⊆ iso (T.P N) D := by
    intro v hv
    rcases mem_union.1 hv with hv | hv
    · obtain ⟨A, hA, rfl⟩ := mem_image.1 hv
      have h2 := hf A hA
      rw [mem_inter, mem_sdiff] at h2
      refine mem_filter.2 ⟨h2.2, fun A' hA' h => ?_⟩
      obtain ⟨h4, h5⟩ := mem_filter.1 hA'
      rw [← low_unique h2.1.2 (mem_filter.1 hA).1 h4 h2.1.1 h] at h5
      exact (mem_filter.1 hA).2.1 h5
    · obtain ⟨h4, h5⟩ := mem_filter.1 hv
      exact mem_filter.2 ⟨h5, fun A hA => low_mem_I.1 h4 A (mem_filter.1 hA).1⟩
  have h4 := card_le_card h3
  rw [card_union_of_disjoint h2, ← h1] at h4
  have h5 : ((T.P N).filter fun A => A ⊆ D).card = (inside (T.P N) D).card := by
    unfold inside
    congr
  unfold Hier.rho pieces
  omega

open Classical in
/-- The chunks contain at most `2κ + |special|` pairs (chunk, vertex of `R`), and at most `(κ + |special|) / (2l)` chunks are
subsets of `R`. -/
theorem low_sumR (T : Hier V) (N : ℕ) {l : ℕ} (hcard : ∀ D ∈ T.P N, 2 * l + 1 ≤ D.card) :
    ∑ A ∈ T.P N, (A ∩ T.R N).card ≤ 2 * (T.P N).card + (T.special N).card ∧
      2 * l * ((T.P N).filter fun A => A ⊆ T.R N).card ≤ (T.P N).card + (T.special N).card := by
  rcases (T.P N).eq_empty_or_nonempty with he | hne
  · rw [he]; simp
  have hF := (T.forest N).2 (T.P N) (Subset.refl _) hne
  set U := (T.P N).biUnion id with hU
  set m : V → ℕ := fun v => ((T.P N).filter fun D => v ∈ D).card with hm
  have hmU : ∀ v ∈ U, 1 ≤ m v := by
    intro v hv
    obtain ⟨A, hA, h⟩ := mem_biUnion.1 hv
    exact card_pos.2 ⟨A, mem_filter.2 ⟨hA, h⟩⟩
  have hs1 : ∑ A ∈ T.P N, A.card = ∑ v ∈ U, m v := by
    refine Eq.trans ?_ (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (A : Finset V) (v : V) => v ∈ A))
    refine sum_congr rfl fun A hA => ?_
    congr 1
    ext v
    simp only [bipartiteAbove, mem_filter]
    exact ⟨fun h => ⟨mem_biUnion.2 ⟨A, hA, h⟩, h⟩, fun h => h.2⟩
  have hs2 : ∑ A ∈ T.P N, (A ∩ T.R N).card = ∑ v ∈ U.filter (fun v => v ∈ T.R N), m v := by
    refine Eq.trans ?_ (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (A : Finset V) (v : V) => v ∈ A))
    refine sum_congr rfl fun A hA => ?_
    congr 1
    ext v
    simp only [bipartiteAbove, mem_filter, mem_inter]
    exact ⟨fun h => ⟨⟨mem_biUnion.2 ⟨A, hA, h.1⟩, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  have hs3 : ∑ v ∈ U, m v = ∑ v ∈ U, (m v - 1) + U.card := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun v hv => by have := hmU v hv; omega
  have hs4 : ∑ v ∈ U.filter (fun v => v ∈ T.R N), m v ≤ ∑ v ∈ U, (2 * (m v - 1) + if v ∈ T.special N then 1 else 0) := by
    rw [sum_filter]
    refine sum_le_sum fun v hv => ?_
    have h1 := hmU v hv
    by_cases hR : v ∈ T.R N
    · rw [ite_eq_left hR]
      obtain ⟨h2, h3 | h3⟩ := low_mem_R.1 hR
      · have h3 : 2 ≤ m v := by rw [hm]; convert h3
        omega
      · rw [ite_eq_left (low_mem_special.2 ⟨h2, h3⟩)]
        omega
    · rw [ite_eq_right hR]
      omega
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, ← card_eq_sum_ones] at hs4
  have hs5 : (U.filter fun v => v ∈ T.special N).card ≤ (T.special N).card :=
    card_le_card fun v hv => (mem_filter.1 hv).2
  refine ⟨by omega, ?_⟩
  set F' := (T.P N).filter fun A => A ⊆ T.R N with hF'
  rcases F'.eq_empty_or_nonempty with he' | hne'
  · rw [he']; simp
  have hf := (T.forest N).2 F' (filter_subset _ _) hne'
  have hf1 : F'.card * (2 * l + 1) ≤ ∑ D ∈ F', D.card :=
    card_nsmul_le_sum _ _ _ fun D hD => hcard D (mem_filter.1 hD).1
  have hf2 : (F'.biUnion id).card ≤ ∑ v ∈ U, ((m v - 1) + if v ∈ T.special N then 1 else 0) := by
    rw [card_eq_sum_ones]
    refine (sum_le_sum fun v hv => ?_).trans (sum_le_sum_of_subset (biUnion_subset_biUnion_of_subset_left _ (filter_subset _ _)))
    obtain ⟨A, hA, hvA⟩ := mem_biUnion.1 hv
    obtain ⟨h2, h3 | h3⟩ := low_mem_R.1 ((mem_filter.1 hA).2 hvA)
    · have h3 : 2 ≤ m v := by rw [hm]; convert h3
      omega
    · rw [ite_eq_left (low_mem_special.2 ⟨h2, h3⟩)]
      omega
  rw [sum_add_distrib, ← sum_filter, ← card_eq_sum_ones] at hf2
  have hf3 : F'.card * (2 * l + 1) = 2 * l * F'.card + F'.card := by ring
  omega

/-- **Lower bound.** If a chunk is not inside `R`, only its vertices in `R` are lost; the few chunks inside `R` lose
`k ≤ |K ∩ R| + (k - 2l - 1)`. -/
theorem lower (T : Hier V) {N : ℕ} (hN : 1 ≤ N) (h1 : univ ∉ T.P 1) (G : SimpleGraph V) {k l : ℕ} (hG : IsKConnected G k)
    (hcard : ∀ D ∈ T.P N, 2 * l + 1 ≤ D.card) (S : Finset (V × Finset V))
    (hS : ∀ s ∈ S, s.1 ∈ T.I N ∧ s.1 ∈ s.2 ∧ ∃ i < N, s.2 ∈ T.P (i + 1)) :
    2 * l * (k * T.rho N univ) ≤
      2 * l * ((kept G (T.P N) (T.R N) S).card + 2 * (T.P N).card + (T.special N).card + ∑ s ∈ S, T.rho N s.2) +
        (k - (2 * l + 1)) * ((T.P N).card + (T.special N).card) := by
  classical
  have hq : T.rho N univ = (T.P N).card + (T.I N).card := by
    have h : inside (T.P N) univ = T.P N := by
      unfold inside
      exact filter_true_of_mem fun D _ => subset_univ D
    unfold Hier.rho pieces Hier.I
    rw [h]
  set Kp := kept G (T.P N) (T.R N) S with hKp
  have hA := sum_le_sum fun A (hA : A ∈ T.P N) =>
    low_chunk T hN h1 G hG hcard S (fun s hs => ⟨(hS s hs).1, (hS s hs).2.2⟩) (fun s hs => (hS s hs).2.1) hA
  have hI := sum_le_sum fun x (hx : x ∈ T.I N) => low_iso T G hG S hx
  rw [sum_const, smul_eq_mul] at hA hI
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul] at hA
  rw [sum_add_distrib] at hI
  rw [← hKp] at hA hI
  obtain ⟨hR, hR'⟩ := low_sumR T N hcard
  have hK : ∑ A ∈ T.P N, (Kp.filter fun e => e.1 ∈ A \ T.R N).card + ∑ x ∈ T.I N, (Kp.filter fun e => e.1 = x).card ≤
      Kp.card := by
    have e1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := T.P N) (t := Kp)
      (fun (A : Finset V) (e : V × V) => e.1 ∈ A \ T.R N)
    have e2 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := T.I N) (t := Kp)
      (fun (x : V) (e : V × V) => e.1 = x)
    simp only [bipartiteAbove, bipartiteBelow] at e1 e2
    rw [e1, e2, ← sum_add_distrib, card_eq_sum_ones]
    refine sum_le_sum fun e he => ?_
    have heR := (low_mem_kept.1 he).2.1
    by_cases heI : e.1 ∈ T.I N
    · have z1 : ((T.P N).filter fun A => e.1 ∈ A \ T.R N) = ∅ :=
        filter_eq_empty_iff.2 fun A hA h => low_mem_I.1 heI A hA (mem_sdiff.1 h).1
      have z2 : ((T.I N).filter fun x => e.1 = x).card ≤ 1 :=
        card_le_one.2 fun x hx y hy => (mem_filter.1 hx).2.symm.trans (mem_filter.1 hy).2
      rw [z1, card_empty]
      omega
    · have z1 : ((T.I N).filter fun x => e.1 = x) = ∅ :=
        filter_eq_empty_iff.2 fun x hx h => heI (h ▸ hx)
      have z2 : ((T.P N).filter fun A => e.1 ∈ A \ T.R N).card ≤ 1 :=
        card_le_one.2 fun A hA A' hA' => low_unique heR (mem_filter.1 hA).1 (mem_filter.1 hA').1
          (mem_sdiff.1 (mem_filter.1 hA).2).1 (mem_sdiff.1 (mem_filter.1 hA').2).1
      rw [z1, card_empty]
      omega
  have hL : ∑ A ∈ T.P N, (S.filter fun s => A ⊆ s.2).card +
      ∑ A ∈ T.P N, (S.filter fun s => ¬ A ⊆ s.2 ∧ ((A \ T.R N) ∩ s.2).Nonempty).card +
      ∑ x ∈ T.I N, (S.filter fun s => x ∈ s.2).card ≤ ∑ s ∈ S, T.rho N s.2 := by
    have e1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := T.P N) (t := S)
      (fun (A : Finset V) (s : V × Finset V) => A ⊆ s.2)
    have e2 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := T.P N) (t := S)
      (fun (A : Finset V) (s : V × Finset V) => ¬ A ⊆ s.2 ∧ ((A \ T.R N) ∩ s.2).Nonempty)
    have e3 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := T.I N) (t := S)
      (fun (x : V) (s : V × Finset V) => x ∈ s.2)
    simp only [bipartiteAbove, bipartiteBelow] at e1 e2 e3
    rw [e1, e2, e3, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun s _ => low_loss T s.2
  set x := ((T.P N).filter fun A => A ⊆ T.R N).card with hx
  have hm : k * T.rho N univ ≤ Kp.card + 2 * (T.P N).card + (T.special N).card + ∑ s ∈ S, T.rho N s.2 +
      x * (k - (2 * l + 1)) := by
    rw [hq, mul_add, mul_comm k, mul_comm k]
    omega
  calc 2 * l * (k * T.rho N univ) ≤ 2 * l * (Kp.card + 2 * (T.P N).card + (T.special N).card + ∑ s ∈ S, T.rho N s.2 +
      x * (k - (2 * l + 1))) := Nat.mul_le_mul_left _ hm
    _ = 2 * l * (Kp.card + 2 * (T.P N).card + (T.special N).card + ∑ s ∈ S, T.rho N s.2) +
      (k - (2 * l + 1)) * (2 * l * x) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hR') _

end Packing
