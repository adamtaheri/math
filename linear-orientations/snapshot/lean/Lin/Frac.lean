import Lin.Inter
import Lin.Count

/-! # A fractional base with small loads in a highly connected graph -/

open Finset Packing

namespace Lin

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- A biset whose outer set is not everything contributes at least `k κ` (without deficiencies). -/
theorem biset_ineq {G : SimpleGraph V} {κ k : ℕ} (hk : κ ≤ k) (hG : IsKConnected G k) {S W : Finset V} (hS : S.Nonempty)
    (hSW : Disjoint S W) (hO : S ∪ W ≠ univ) :
    k * κ ≤ k * W.card + ∑ h ∈ S, min (k * κ) (κ * (univ.filter fun t => G.Adj t h ∧ t ∉ S ∪ W).card) := by
  set d : V → ℕ := fun h => (univ.filter fun t => G.Adj t h ∧ t ∉ S ∪ W).card with hd
  change k * κ ≤ k * W.card + ∑ h ∈ S, min (k * κ) (κ * d h)
  rcases le_or_gt κ W.card with hw | hw
  · exact (Nat.mul_le_mul_left k hw).trans (Nat.le_add_right _ _)
  obtain ⟨K, hK⟩ : ∃ K, k = W.card + K := ⟨k - W.card, by omega⟩
  have hK1 : 1 ≤ K := by omega
  -- it is enough that the sum is at least `K κ`
  have suff : K * κ ≤ ∑ h ∈ S, min (k * κ) (κ * d h) → k * κ ≤ k * W.card + ∑ h ∈ S, min (k * κ) (κ * d h) := by
    intro h
    have : W.card * κ ≤ k * W.card := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hk
    calc k * κ = W.card * κ + K * κ := by rw [hK]; ring
      _ ≤ _ := Nat.add_le_add this h
  apply suff
  by_cases hP : ∀ h ∈ S, 1 ≤ d h
  · have hdeg : ∀ h ∈ S, K + 1 ≤ d h + S.card := by
      intro h hh
      have h1 := hG.le_degree h
      have h2 : (univ.filter fun w => G.Adj h w) ⊆ (univ.filter fun t => G.Adj t h ∧ t ∉ S ∪ W) ∪ (S.erase h ∪ W) := by
        intro t ht
        have ht := (mem_filter.1 ht).2
        by_cases htO : t ∈ S ∪ W
        · refine mem_union_right _ ?_
          rcases mem_union.1 htO with h3 | h3
          · exact mem_union_left _ (mem_erase.2 ⟨ht.ne', h3⟩)
          · exact mem_union_right _ h3
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, ht.symm, htO⟩)
      have h3 := (card_le_card h2).trans (card_union_le _ _)
      have h4 := card_union_le (S.erase h) W
      have h5 := card_erase_of_mem hh
      have h6 : 0 < S.card := card_pos.2 ⟨h, hh⟩
      change _ ≤ d h + _ at h3
      omega
    have hs1 := hS.card_pos
    rcases le_or_gt K S.card with hs | hs
    · calc K * κ ≤ S.card * κ := Nat.mul_le_mul_right _ hs
        _ = ∑ _h ∈ S, κ := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := sum_le_sum fun h hh => le_min (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_mul_of_pos_right _ (hP h hh))
    · obtain ⟨e, he⟩ : ∃ e, K = S.card + e := ⟨K - S.card, by omega⟩
      calc K * κ ≤ (S.card * (e + 1)) * κ := by
            refine Nat.mul_le_mul_right _ ?_
            rw [he]; nlinarith [Nat.mul_le_mul_right e hs1]
        _ = ∑ _h ∈ S, (e + 1) * κ := by rw [sum_const, smul_eq_mul, mul_assoc]
        _ ≤ _ := sum_le_sum fun h hh => le_min (Nat.mul_le_mul_right _ (by omega)) (by
            rw [mul_comm]; exact Nat.mul_le_mul_left _ (by have := hdeg h hh; omega))
  · push Not at hP
    obtain ⟨s0, hs0, hd0⟩ := hP
    have hcut := hG.cut (S := S.filter fun h => d h = 0) (T := univ \ (S ∪ W)) (W := W ∪ S.filter fun h => d h ≠ 0)
      ⟨s0, mem_filter.2 ⟨hs0, by omega⟩⟩ (by
        rw [← ne_empty_iff_nonempty, Ne, sdiff_eq_empty_iff_subset]
        exact fun h => hO (univ_subset_iff.1 h))
      (by
        rw [disjoint_left]; intro x hx hx'
        exact (mem_sdiff.1 hx').2 (mem_union_left _ (mem_filter.1 hx).1))
      (by
        rw [disjoint_left]; intro x hx hx'
        rcases mem_union.1 hx' with h | h
        · exact disjoint_left.1 hSW (mem_filter.1 hx).1 h
        · exact (mem_filter.1 h).2 (mem_filter.1 hx).2)
      (by
        rw [disjoint_left]; intro x hx hx'
        rcases mem_union.1 hx' with h | h
        · exact (mem_sdiff.1 hx).2 (mem_union_right _ h)
        · exact (mem_sdiff.1 hx).2 (mem_union_left _ (mem_filter.1 h).1))
      (by
        ext x
        simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and, iff_true]
        tauto)
    have h0 : (((S.filter fun h => d h = 0) ×ˢ (univ \ (S ∪ W))).filter fun e => G.Adj e.1 e.2) = ∅ := by
      refine filter_eq_empty_iff.2 ?_
      rintro ⟨x, y⟩ hxy hadj
      obtain ⟨hx, hy⟩ := mem_product.1 hxy
      have hx2 := (mem_filter.1 hx).2
      have : y ∈ (univ.filter fun t => G.Adj t x ∧ t ∉ S ∪ W) := mem_filter.2 ⟨mem_univ _, hadj.symm, (mem_sdiff.1 hy).2⟩
      rw [card_eq_zero.1 hx2] at this
      simp at this
    rw [h0, card_empty, zero_add] at hcut
    have hcu := card_union_le W (S.filter fun h => d h ≠ 0)
    calc K * κ ≤ (S.filter fun h => d h ≠ 0).card * κ := Nat.mul_le_mul_right _ (by omega)
      _ = ∑ _h ∈ S.filter (fun h => d h ≠ 0), κ := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ h ∈ S.filter (fun h => d h ≠ 0), min (k * κ) (κ * d h) := sum_le_sum fun h hh =>
          le_min (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (mem_filter.1 hh).2))
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

/-- Sums over `V` split along a partition. -/
theorem IsPart.sum_eq {P : Finset (Finset V × Finset V)} (hP : IsPart P) {M : Type*} [AddCommMonoid M] (f : V → M) :
    ∑ v, f v = ∑ X ∈ P, ∑ v ∈ X.1, f v := by
  rw [← sum_biUnion (fun X hX Y hY hXY => hP.pair X hX Y hY hXY)]
  refine sum_congr ?_ fun _ _ => rfl
  ext v
  simpa using hP.cover v

open Classical in
/-- **The counting inequality.** For `h` in the inner set of a member `(S,W)` of the partition the inner count is the number of neighbours of `h` outside `S ∪ W`.
`r : V → ℕ` with `r ≤ 1` and `∑ r ≤ κ` are the prescribed deficiencies. -/
theorem part_ineq {G : SimpleGraph V} {κ k : ℕ} (hκ : 1 ≤ κ) (hk : 2 * κ ≤ k) (hG : IsKConnected G k) (r : V → ℕ) (hr1 : ∀ v, r v ≤ 1)
    (hr : ∑ v, r v ≤ κ) {P : Finset (Finset V × Finset V)} (hP : IsPart P) :
    (k : ℤ) * κ * ((P.card : ℤ) - 1) ≤ ∑ X ∈ P, ((k : ℤ) * X.2.card +
      ∑ h ∈ X.1, min ((k : ℤ) * ((κ : ℤ) - r h)) (κ * ((univ.filter fun t => G.Adj t h ∧ t ∉ X.1 ∪ X.2).card : ℤ))) := by
  have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg _
  -- members with a nonempty outside
  have hA : ∀ X ∈ P, X.1 ∪ X.2 ≠ univ → (k : ℤ) * κ - k * ∑ h ∈ X.1, (r h : ℤ) ≤ (k : ℤ) * X.2.card +
      ∑ h ∈ X.1, min ((k : ℤ) * ((κ : ℤ) - r h)) (κ * ((univ.filter fun t => G.Adj t h ∧ t ∉ X.1 ∪ X.2).card : ℤ)) := by
    intro X hX hO
    have h1 := biset_ineq (κ := κ) (by omega) hG (hP.nonempty X hX) (hP.disj X hX) hO
    have h1' : (k : ℤ) * κ ≤ k * X.2.card + ∑ h ∈ X.1, min ((k : ℤ) * κ)
        (κ * ((univ.filter fun t => G.Adj t h ∧ t ∉ X.1 ∪ X.2).card : ℤ)) := by exact_mod_cast h1
    have h2 : ∑ h ∈ X.1, (min ((k : ℤ) * κ) (κ * ((univ.filter fun t => G.Adj t h ∧ t ∉ X.1 ∪ X.2).card : ℤ)) - k * r h) ≤
        ∑ h ∈ X.1, min ((k : ℤ) * ((κ : ℤ) - r h)) (κ * ((univ.filter fun t => G.Adj t h ∧ t ∉ X.1 ∪ X.2).card : ℤ)) := by
      refine sum_le_sum fun h _ => ?_
      have h3 : (0 : ℤ) ≤ k * r h := by positivity
      refine le_min ?_ ?_
      · have := min_le_left ((k : ℤ) * κ) (κ * ((univ.filter fun t => G.Adj t h ∧ t ∉ X.1 ∪ X.2).card : ℤ))
        rw [mul_sub]; linarith
      · have := min_le_right ((k : ℤ) * κ) (κ * ((univ.filter fun t => G.Adj t h ∧ t ∉ X.1 ∪ X.2).card : ℤ))
        linarith
    rw [sum_sub_distrib, ← mul_sum] at h2
    linarith
  -- members whose outer set is everything
  have hB : ∀ X ∈ P, X.1 ∪ X.2 = univ → (k : ℤ) * (Fintype.card V : ℤ) - k * X.1.card ≤ (k : ℤ) * X.2.card +
      ∑ h ∈ X.1, min ((k : ℤ) * ((κ : ℤ) - r h)) (κ * ((univ.filter fun t => G.Adj t h ∧ t ∉ X.1 ∪ X.2).card : ℤ)) := by
    intro X hX hO
    have h1 : (Fintype.card V : ℤ) = X.1.card + X.2.card := by
      rw [← card_univ, ← hO, card_union_of_disjoint (hP.disj X hX)]; push_cast; ring
    have h2 : (0 : ℤ) ≤ ∑ h ∈ X.1, min ((k : ℤ) * ((κ : ℤ) - r h))
        (κ * ((univ.filter fun t => G.Adj t h ∧ t ∉ X.1 ∪ X.2).card : ℤ)) := by
      refine sum_nonneg fun h _ => le_min (mul_nonneg hk0 ?_) (by positivity)
      have := hr1 h
      have : (r h : ℤ) ≤ κ := by exact_mod_cast this.trans hκ
      linarith
    rw [h1, mul_add]; linarith
  by_cases hJ : ∃ X0 ∈ P, X0.1 ∪ X0.2 = univ
  · obtain ⟨X0, hX0, hU⟩ := hJ
    have hcard : (Fintype.card V : ℤ) = ∑ X ∈ P, (X.1.card : ℤ) := by
      have := hP.sum_eq fun _ => (1 : ℤ)
      simpa using this
    have hn : (κ : ℤ) ≤ Fintype.card V := by
      have := hG.1
      exact_mod_cast (show κ ≤ Fintype.card V by omega)
    have hkn : (0 : ℤ) ≤ k * ((Fintype.card V : ℤ) - κ) := mul_nonneg hk0 (by linarith)
    have hsum : ∑ X ∈ P, ((k : ℤ) * κ - k * X.1.card + if X = X0 then (k : ℤ) * ((Fintype.card V : ℤ) - κ) else 0) ≤
        ∑ X ∈ P, ((k : ℤ) * X.2.card +
      ∑ h ∈ X.1, min ((k : ℤ) * ((κ : ℤ) - r h)) (κ * ((univ.filter fun t => G.Adj t h ∧ t ∉ X.1 ∪ X.2).card : ℤ))) := by
      refine sum_le_sum fun X hX => ?_
      by_cases hXU : X.1 ∪ X.2 = univ
      · refine le_trans ?_ (hB X hX hXU)
        split_ifs
        · rw [mul_sub]; linarith
        · rw [mul_sub] at hkn; linarith
      · have hne : X ≠ X0 := by rintro rfl; exact hXU hU
        rw [ite_eq_right hne, add_zero]
        refine le_trans ?_ (hA X hX hXU)
        have : ∑ h ∈ X.1, (r h : ℤ) ≤ X.1.card := by
          have h1 : ∑ h ∈ X.1, r h ≤ ∑ _h ∈ X.1, 1 := sum_le_sum fun h _ => hr1 h
          rw [sum_const, smul_eq_mul, mul_one] at h1
          exact_mod_cast h1
        have := mul_le_mul_of_nonneg_left this hk0
        linarith
    refine le_trans (le_of_eq ?_) hsum
    rw [sum_add_distrib, sum_sub_distrib, sum_const, ← mul_sum, ← hcard, sum_ite_eq' P X0, ite_eq_left hX0, nsmul_eq_mul]
    ring
  · push Not at hJ
    refine le_trans ?_ (sum_le_sum fun X hX => hA X hX (hJ X hX))
    rw [sum_sub_distrib, sum_const, ← mul_sum, ← hP.sum_eq fun v => (r v : ℤ), nsmul_eq_mul]
    have : ∑ v, (r v : ℤ) ≤ κ := by exact_mod_cast hr
    have := mul_le_mul_of_nonneg_left this hk0
    linarith

/-- The rank function of a partition matroid. -/
def partRank {Z : Type*} [DecidableEq Z] (hd : Z → V) (b : V → ℕ) : RankFn Z where
  r A := ∑ h, min (b h : ℤ) ((A.filter (hd · = h)).card : ℤ)
  empty := by simp
  mono {A B} hAB := sum_le_sum fun h _ => min_le_min le_rfl (by exact_mod_cast card_le_card (filter_subset_filter _ hAB))
  submod A B := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun h _ => ?_
    have h1 : ((A ∩ B).filter (hd · = h)).card + ((A ∪ B).filter (hd · = h)).card =
        (A.filter (hd · = h)).card + (B.filter (hd · = h)).card := by
      rw [filter_inter_distrib, filter_union, add_comm, card_union_add_card_inter]
    have h2 : ((A ∩ B).filter (hd · = h)).card ≤ (A.filter (hd · = h)).card :=
      card_le_card (filter_subset_filter _ inter_subset_left)
    have h3 : ((A ∩ B).filter (hd · = h)).card ≤ (B.filter (hd · = h)).card :=
      card_le_card (filter_subset_filter _ inter_subset_right)
    omega
  single e := by
    calc ∑ h, min (b h : ℤ) ((({e} : Finset Z).filter (hd · = h)).card : ℤ)
        ≤ ∑ h, if hd e = h then (1 : ℤ) else 0 := by
          refine sum_le_sum fun h _ => (min_le_right _ _).trans ?_
          rw [filter_singleton]; split_ifs <;> simp
      _ = 1 := by simp

theorem partRank_indep {Z : Type*} [DecidableEq Z] [Fintype Z] {hd : Z → V} {b : V → ℕ} {F : Finset Z} (hF : (partRank hd b).Indep F) (h : V) :
    (F.filter (hd · = h)).card ≤ b h := by
  have h1 := hF (univ.filter (hd · = h))
  have h2 : F ∩ univ.filter (hd · = h) = F.filter (hd · = h) := by ext; simp
  rw [h2] at h1
  have h3 : (partRank hd b).r (univ.filter (hd · = h)) ≤ ∑ h', if h = h' then (b h : ℤ) else 0 := by
    refine sum_le_sum fun h' _ => ?_
    split_ifs with hh
    · subst hh; exact min_le_left _ _
    · refine (min_le_right _ _).trans ?_
      rw [filter_filter, filter_eq_empty_iff.2 (fun x _ hx => hh (hx.1.symm.trans hx.2))]
      simp
  rw [sum_ite_eq, ite_eq_left (mem_univ _)] at h3
  exact_mod_cast h1.trans h3

open Classical in
/-- **Lemma 3.** A fractional base with small loads and prescribed bounds on the indegrees. -/
theorem exists_frac {G : SimpleGraph V} {κ k : ℕ} (hκ : 1 ≤ κ) (hk : 2 * κ ≤ k) (hG : IsKConnected G k) (r : V → ℕ) (hr1 : ∀ v, r v ≤ 1)
    (hr : ∑ v, r v ≤ κ) :
    ∃ z : V × V → ℝ, (∀ a, 0 ≤ z a) ∧ (∀ a, z a ≤ κ / k) ∧ (∀ a, ¬ G.Adj a.1 a.2 → z a = 0) ∧
      ∑ a, z a = κ * ((Fintype.card V : ℝ) - 1) ∧
      (∀ S W : Finset V, S.Nonempty → Disjoint S W → ∑ a ∈ univ.filter (Ind S W), z a ≤ (bf κ S W : ℝ)) ∧
      ∀ h : V, ∑ t, z (t, h) ≤ (κ : ℝ) - r h := by
  have hk1 : 1 ≤ k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
  have hn : 1 ≤ Fintype.card V := by have := hG.1; omega
  let Z := {a : V × V // G.Adj a.1 a.2} × Fin κ
  let arc : Z → V × V := fun e => e.1.1
  have hrκ : ∀ h, r h ≤ κ := fun h => (hr1 h).trans hκ
  obtain ⟨ρ, hρ1, hρ2, -⟩ := count_matroid arc hκ hk1
  let ρ₂ : RankFn Z := partRank (fun e => (arc e).2) fun h => k * (κ - r h)
  have key : ∀ A : Finset Z, ((k * κ * (Fintype.card V - 1) : ℕ) : ℤ) ≤ ρ.r A + ρ₂.r Aᶜ := by
    intro A
    obtain ⟨P, hP, hA⟩ := hρ2 A
    -- not induced elements, by head
    have hcount : ∀ X ∈ P, ∀ h ∈ X.1, (univ.filter fun e : Z => (∀ Y ∈ P, ¬ Ind Y.1 Y.2 (arc e)) ∧ (arc e).2 = h).card =
        κ * (univ.filter fun t => G.Adj t h ∧ t ∉ X.1 ∪ X.2).card := by
      intro X hX h hh
      have : (univ.filter fun e : Z => (∀ Y ∈ P, ¬ Ind Y.1 Y.2 (arc e)) ∧ (arc e).2 = h).card =
          ((univ.filter fun t => G.Adj t h ∧ t ∉ X.1 ∪ X.2) ×ˢ (univ : Finset (Fin κ))).card := by
        refine card_bij (fun e _ => ((arc e).1, e.2)) ?_ ?_ ?_
        · rintro ⟨⟨⟨t, h'⟩, hadj⟩, i⟩ he
          obtain ⟨h1, h2⟩ := (mem_filter.1 he).2
          change h' = h at h2
          subst h2
          exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hadj, fun ht => h1 X hX ⟨hh, ht⟩⟩, mem_univ _⟩
        · rintro ⟨⟨⟨t, h'⟩, hadj⟩, i⟩ he ⟨⟨⟨t2, h2'⟩, hadj2⟩, i2⟩ he2 heq
          have h2 : h' = h := (mem_filter.1 he).2.2
          have h3 : h2' = h := (mem_filter.1 he2).2.2
          subst h2 h3
          obtain ⟨h4, h5⟩ := Prod.mk.inj heq
          change t = t2 at h4
          change i = i2 at h5
          subst h4 h5
          rfl
        · rintro ⟨t, i⟩ ht
          obtain ⟨-, hadj, htO⟩ := mem_filter.1 (mem_product.1 ht).1
          refine ⟨(⟨(t, h), hadj⟩, i), mem_filter.2 ⟨mem_univ _, ?_, rfl⟩, rfl⟩
          rintro Y hY ⟨hY1, hY2⟩
          have : Y = X := by
            by_contra hne
            exact disjoint_left.1 (hP.pair Y hY X hX hne) hY1 hh
          exact htO (this ▸ hY2)
      rw [this, card_product, card_univ, Fintype.card_fin, mul_comm]
    -- the lower bound by heads
    have hlow : ∑ h, min ((k * (κ - r h) : ℕ) : ℤ)
          ((univ.filter fun e : Z => (∀ Y ∈ P, ¬ Ind Y.1 Y.2 (arc e)) ∧ (arc e).2 = h).card : ℤ) ≤
        ((A.filter fun a => ∀ X ∈ P, ¬ Ind X.1 X.2 (arc a)).card : ℤ) + ρ₂.r Aᶜ := by
      have h1 : ((A.filter fun a => ∀ X ∈ P, ¬ Ind X.1 X.2 (arc a)).card : ℤ) =
          ∑ h, (((A.filter fun a => ∀ X ∈ P, ¬ Ind X.1 X.2 (arc a)).filter fun e => (arc e).2 = h).card : ℤ) := by
        exact_mod_cast card_eq_sum_card_fiberwise (f := fun e : Z => (arc e).2) (t := univ) (fun _ _ => mem_univ _)
      rw [h1]
      change _ ≤ _ + ∑ h, min ((k * (κ - r h) : ℕ) : ℤ) ((Aᶜ.filter fun e => (arc e).2 = h).card : ℤ)
      rw [← sum_add_distrib]
      refine sum_le_sum fun h _ => ?_
      have h2 : (univ.filter fun e : Z => (∀ Y ∈ P, ¬ Ind Y.1 Y.2 (arc e)) ∧ (arc e).2 = h) ⊆
          ((A.filter fun a => ∀ X ∈ P, ¬ Ind X.1 X.2 (arc a)).filter fun e => (arc e).2 = h) ∪
            (Aᶜ.filter fun e => (arc e).2 = h) := by
        intro e he
        obtain ⟨-, h3, h4⟩ := mem_filter.1 he
        by_cases heA : e ∈ A
        · exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨heA, h3⟩, h4⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_compl.2 heA, h4⟩)
      have h3 := (card_le_card h2).trans (card_union_le _ _)
      omega
    have hpi := part_ineq hκ hk hG r hr1 hr hP
    have hsplit : ∑ h, min ((k * (κ - r h) : ℕ) : ℤ)
          ((univ.filter fun e : Z => (∀ Y ∈ P, ¬ Ind Y.1 Y.2 (arc e)) ∧ (arc e).2 = h).card : ℤ) =
        ∑ X ∈ P, ∑ h ∈ X.1, min ((k : ℤ) * ((κ : ℤ) - r h)) (κ * ((univ.filter fun t => G.Adj t h ∧ t ∉ X.1 ∪ X.2).card : ℤ)) := by
      rw [hP.sum_eq]
      refine sum_congr rfl fun X hX => sum_congr rfl fun h hh => ?_
      rw [hcount X hX h hh]
      push_cast [Nat.cast_sub (hrκ h)]
      rfl
    have hbf : ∑ X ∈ P, bf κ X.1 X.2 = κ * ((Fintype.card V : ℤ) - P.card) + ∑ X ∈ P, (X.2.card : ℤ) := by
      have hcard : (Fintype.card V : ℤ) = ∑ X ∈ P, (X.1.card : ℤ) := by
        have := hP.sum_eq fun _ => (1 : ℤ)
        simpa using this
      unfold bf
      rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← hcard]
      simp
    rw [sum_add_distrib, ← mul_sum, ← hsplit] at hpi
    rw [hA, hbf]
    push_cast [Nat.cast_sub hn]
    push_cast at hlow hpi
    linear_combination hlow + hpi
  obtain ⟨F, hFc, hF1, hF2⟩ := matroid_intersection ρ ρ₂ _ key
  -- counting over a set of arcs
  have hsum : ∀ T : Finset (V × V), ∑ a ∈ T, ((F.filter (arc · = a)).card : ℝ) / k = ((F.filter (arc · ∈ T)).card : ℝ) / k := by
    intro T
    rw [← sum_div]
    congr 1
    rw [card_eq_sum_card_fiberwise (s := F.filter (arc · ∈ T)) (f := arc) (t := T) (fun e he => (mem_filter.1 he).2)]
    push_cast
    refine sum_congr rfl fun a ha => ?_
    congr 2
    ext e
    simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ ha⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  refine ⟨fun a => ((F.filter (arc · = a)).card : ℝ) / k, fun a => by positivity, fun a => ?_, fun a ha => ?_, ?_, ?_, fun h => ?_⟩
  · refine div_le_div_of_nonneg_right ?_ hkR.le
    have : (F.filter (arc · = a)).card ≤ (univ : Finset (Fin κ)).card := by
      refine card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) ?_
      rintro ⟨⟨a1, h1⟩, i⟩ he ⟨⟨a2, h2⟩, j⟩ he' hij
      have e1 : a1 = a := (mem_filter.1 (mem_coe.1 he)).2
      have e2 : a2 = a := (mem_filter.1 (mem_coe.1 he')).2
      change i = j at hij
      subst e1 e2 hij
      rfl
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  · have : F.filter (arc · = a) = ∅ := filter_eq_empty_iff.2 fun e _ he => ha (he ▸ e.1.2)
    simp [this]
  · rw [hsum univ, filter_true_of_mem fun _ _ => mem_univ _, hFc]
    push_cast [Nat.cast_sub hn]
    field_simp
  · intro S W hS hSW
    rw [hsum, div_le_iff₀ hkR]
    have h1 := hF1
    have h2 := hρ1 F hF1 S W hS hSW
    have h3 : F.filter (arc · ∈ univ.filter (Ind S W)) = F.filter fun a => Ind S W (arc a) := by ext; simp
    rw [h3, mul_comm]
    exact_mod_cast h2
  · have h1 : ∑ t, ((F.filter (arc · = (t, h))).card : ℝ) / k = ((F.filter fun e => (arc e).2 = h).card : ℝ) / k := by
      rw [← sum_div]
      congr 1
      rw [card_eq_sum_card_fiberwise (f := fun e : Z => (arc e).1) (t := univ) (fun _ _ => mem_univ _)]
      push_cast
      refine sum_congr rfl fun t _ => ?_
      congr 2
      ext e
      simp only [mem_filter, Prod.ext_iff]
      tauto
    rw [h1, div_le_iff₀ hkR]
    have h2 := partRank_indep hF2 h
    have h3 : ((F.filter fun e => (arc e).2 = h).card : ℝ) ≤ ((k * (κ - r h) : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_mul, Nat.cast_sub (hrκ h)] at h3
    linarith

end Lin
