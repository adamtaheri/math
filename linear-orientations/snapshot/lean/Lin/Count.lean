import Lin.Defs

/-! # The count matroid on arcs, with its rank formula -/

open Finset

namespace Lin

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace CountM

/-- number of elements of `F` induced by the pair (inner set, outer set) -/
def cnt {Z : Type*} (arc : Z → V × V) (F : Finset Z) (X : Finset V × Finset V) : Finset Z :=
  F.filter fun a => (arc a).2 ∈ X.1 ∧ (arc a).1 ∈ X.2

/-- the bound in terms of inner and outer set -/
def g (κ q : ℕ) (X : Finset V × Finset V) : ℤ :=
  q * ((κ : ℤ) * ((X.1.card : ℤ) - 1) + ((X.2.card : ℤ) - X.1.card))

/-- independence -/
def I {Z : Type*} (arc : Z → V × V) (κ q : ℕ) (F : Finset Z) : Prop :=
  ∀ X : Finset V × Finset V, X.1.Nonempty → X.1 ⊆ X.2 → ((cnt arc F X).card : ℤ) ≤ g κ q X

/-- tight pairs whose inner set contains `v` -/
def T {Z : Type*} (arc : Z → V × V) (κ q : ℕ) (F : Finset Z) (v : V) : Set (Finset V × Finset V) :=
  {X | v ∈ X.1 ∧ X.1 ⊆ X.2 ∧ ((cnt arc F X).card : ℤ) = g κ q X}

variable {Z : Type*} [DecidableEq Z] {arc : Z → V × V} {κ q : ℕ}

omit [Fintype V] in
lemma g_mod (X Y : Finset V × Finset V) : g κ q (X ⊓ Y) + g κ q (X ⊔ Y) = g κ q X + g κ q Y := by
  have h1 := card_inter_add_card_union X.1 Y.1
  have h2 := card_inter_add_card_union X.2 Y.2
  have h1' : ((X.1 ∩ Y.1).card : ℤ) + (X.1 ∪ Y.1).card = X.1.card + Y.1.card := by exact_mod_cast h1
  have h2' : ((X.2 ∩ Y.2).card : ℤ) + (X.2 ∪ Y.2).card = X.2.card + Y.2.card := by exact_mod_cast h2
  simp only [g, Prod.fst_inf, Prod.snd_inf, Prod.fst_sup, Prod.snd_sup]
  linear_combination ((q : ℤ) * κ - q) * h1' + (q : ℤ) * h2'

omit [Fintype V] in
lemma cnt_super (F : Finset Z) (X Y : Finset V × Finset V) :
    (cnt arc F X).card + (cnt arc F Y).card ≤ (cnt arc F (X ⊓ Y)).card + (cnt arc F (X ⊔ Y)).card := by
  rw [← card_inter_add_card_union (cnt arc F X) (cnt arc F Y)]
  apply Nat.add_le_add <;> apply card_le_card <;> intro a ha <;>
    simp only [cnt, mem_inter, mem_union, mem_filter, Prod.fst_inf, Prod.snd_inf, Prod.fst_sup, Prod.snd_sup
] at ha ⊢ <;> tauto

omit [Fintype V] in
lemma T_sup {F : Finset Z} (hF : I arc κ q F) (v : V) :
    ∀ X ∈ T arc κ q F v, ∀ Y ∈ T arc κ q F v, X ⊔ Y ∈ T arc κ q F v := by
  rintro X ⟨hX1, hX2, hX3⟩ Y ⟨hY1, hY2, hY3⟩
  have hsub : (X ⊔ Y).1 ⊆ (X ⊔ Y).2 := union_subset_union hX2 hY2
  have hv : v ∈ (X ⊔ Y).1 := mem_union_left _ hX1
  refine ⟨hv, hsub, le_antisymm (hF _ ⟨v, hv⟩ hsub) ?_⟩
  have h1 := hF (X ⊓ Y) ⟨v, mem_inter.2 ⟨hX1, hY1⟩⟩ (inter_subset_inter hX2 hY2)
  have h2 := g_mod (κ := κ) (q := q) X Y
  have h3 : ((cnt arc F X).card : ℤ) + (cnt arc F Y).card ≤ (cnt arc F (X ⊓ Y)).card + (cnt arc F (X ⊔ Y)).card := by
    exact_mod_cast cnt_super F X Y
  linarith

omit [Fintype V] [DecidableEq Z] in
lemma T_single {F : Finset Z} (hF : I arc κ q F) (v : V) : (({v}, {v}) : Finset V × Finset V) ∈ T arc κ q F v := by
  have h := hF ({v}, {v}) ⟨v, by simp⟩ (Subset.refl _)
  have hg : g κ q (({v}, {v}) : Finset V × Finset V) = 0 := by simp [g]
  refine ⟨by simp, Subset.refl _, le_antisymm h ?_⟩
  rw [hg]; positivity

lemma exists_top {F : Finset Z} (hF : I arc κ q F) (v : V) :
    ∃ X ∈ T arc κ q F v, ∀ Y ∈ T arc κ q F v, Y ≤ X := by
  classical
  let t : Finset (Finset V × Finset V) := univ.filter fun X => X ∈ T arc κ q F v
  have ht : t.Nonempty := ⟨_, mem_filter.2 ⟨mem_univ _, T_single hF v⟩⟩
  refine ⟨t.sup' ht id, Finset.sup'_mem _ (T_sup hF v) t ht id fun i hi => (mem_filter.1 hi).2, fun Y hY => ?_⟩
  exact Finset.le_sup' id (mem_filter.2 ⟨mem_univ _, hY⟩)

omit [Fintype V] [DecidableEq Z] in
lemma I_mono {F G : Finset Z} (h : F ⊆ G) (hG : I arc κ q G) : I arc κ q F := fun X h1 h2 =>
  le_trans (by exact_mod_cast card_le_card (filter_subset_filter _ h)) (hG X h1 h2)

/-- rank formula value -/
def val (arc : Z → V × V) (κ q : ℕ) (A : Finset Z) (P : Finset (Finset V × Finset V)) : ℤ :=
  q * ∑ X ∈ P, bf κ X.1 X.2 + ((A.filter fun a => ∀ X ∈ P, ¬ Ind X.1 X.2 (arc a)).card : ℤ)

omit [Fintype V] [DecidableEq Z] in
lemma I_bf {F : Finset Z} (hF : I arc κ q F) (S W : Finset V) (hS : S.Nonempty) (hd : Disjoint S W) :
    ((F.filter fun a => Ind S W (arc a)).card : ℤ) ≤ q * bf κ S W := by
  have h := hF (S, S ∪ W) hS subset_union_left
  have hc : (((S ∪ W).card : ℕ) : ℤ) = S.card + W.card := by exact_mod_cast card_union_of_disjoint hd
  simp only [g, cnt, hc] at h
  simpa [bf, Ind] using h

lemma card_split {P : Finset (Finset V × Finset V)} (hP : IsPart P) (F : Finset Z) :
    F.card = ∑ X ∈ P, (F.filter fun a => Ind X.1 X.2 (arc a)).card
      + (F.filter fun a => ∀ X ∈ P, ¬ Ind X.1 X.2 (arc a)).card := by
  classical
  rw [← card_biUnion]
  · rw [← card_union_of_disjoint]
    · congr 1
      ext a
      simp only [mem_union, mem_biUnion, mem_filter]
      constructor
      · intro ha
        by_cases h : ∃ X ∈ P, Ind X.1 X.2 (arc a)
        · obtain ⟨X, hX, h⟩ := h
          exact Or.inl ⟨X, hX, ha, h⟩
        · push Not at h
          exact Or.inr ⟨ha, h⟩
      · rintro (⟨X, _, ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    · rw [disjoint_left]
      intro a ha hb
      simp only [mem_biUnion, mem_filter] at ha hb
      obtain ⟨X, hX, _, h⟩ := ha
      exact hb.2 X hX h
  · intro X hX Y hY hne
    rw [Function.onFun, disjoint_left]
    intro a ha hb
    exact disjoint_left.1 (hP.pair X hX Y hY hne) (mem_filter.1 ha).2.1 (mem_filter.1 hb).2.1

lemma le_val {F A : Finset Z} (hF : I arc κ q F) (hFA : F ⊆ A) {P : Finset (Finset V × Finset V)} (hP : IsPart P) :
    (F.card : ℤ) ≤ val arc κ q A P := by
  rw [card_split (arc := arc) hP F, val, mul_sum]
  push_cast
  apply add_le_add
  · exact sum_le_sum fun X hX => I_bf hF _ _ (hP.nonempty X hX) (hP.disj X hX)
  · exact_mod_cast card_le_card (filter_subset_filter _ hFA)

lemma exists_part {F A : Finset Z} (hF : I arc κ q F) (hFA : F ⊆ A)
    (hmax : ∀ a ∈ A, a ∉ F → ¬ I arc κ q (insert a F)) :
    ∃ P : Finset (Finset V × Finset V), IsPart P ∧ (F.card : ℤ) = val arc κ q A P := by
  classical
  choose t ht htop using exists_top hF
  have key : ∀ u v, u ∈ (t v).1 → t u = t v := by
    intro u v h
    have h1 : t v ≤ t u := htop u _ ⟨h, (ht v).2⟩
    exact le_antisymm (htop v _ ⟨h1.1 (ht v).1, (ht u).2⟩) h1
  have hind : ∀ v a, Ind (t v).1 ((t v).2 \ (t v).1) a ↔ a.2 ∈ (t v).1 ∧ a.1 ∈ (t v).2 := by
    intro v a
    rw [Ind, union_sdiff_of_subset (ht v).2.1]
  let P : Finset (Finset V × Finset V) := univ.image fun v => ((t v).1, (t v).2 \ (t v).1)
  have hP : IsPart P := by
    constructor
    · intro X hX
      obtain ⟨v, _, rfl⟩ := mem_image.1 hX
      exact ⟨v, (ht v).1⟩
    · intro X hX
      obtain ⟨v, _, rfl⟩ := mem_image.1 hX
      exact disjoint_sdiff
    · intro X hX Y hY hne
      obtain ⟨v, _, rfl⟩ := mem_image.1 hX
      obtain ⟨u, _, rfl⟩ := mem_image.1 hY
      rw [disjoint_left]
      intro w h1 h2
      apply hne
      rw [← key w v h1, ← key w u h2]
    · intro v
      exact ⟨_, mem_image_of_mem _ (mem_univ v), (ht v).1⟩
  refine ⟨P, hP, ?_⟩
  rw [card_split (arc := arc) hP F, val, mul_sum]
  push_cast
  congr 1
  · refine sum_congr rfl fun X hX => ?_
    obtain ⟨v, _, rfl⟩ := mem_image.1 hX
    have h3 := (ht v).2.2
    have hc : (((t v).2 \ (t v).1).card : ℤ) = (t v).2.card - (t v).1.card := by
      rw [card_sdiff_of_subset (ht v).2.1, Nat.cast_sub (card_le_card (ht v).2.1)]
    simp only [hind, bf, hc]
    exact h3
  · congr 2
    ext a
    simp only [mem_filter]
    refine ⟨fun h => ⟨hFA h.1, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    by_contra haF
    have hn := hmax a h.1 haF
    simp only [I, not_forall, not_le] at hn
    obtain ⟨X, h1, h2, h3⟩ := hn
    have h4 := hF X h1 h2
    have haX : (arc a).2 ∈ X.1 ∧ (arc a).1 ∈ X.2 := by
      by_contra hna
      have : cnt arc (insert a F) X = cnt arc F X := by
        rw [cnt, filter_insert, ite_eq_right hna]; rfl
      rw [this] at h3
      omega
    have h5 : (cnt arc (insert a F) X).card ≤ (cnt arc F X).card + 1 := by
      rw [cnt, filter_insert, ite_eq_left haX]
      exact card_insert_le _ _
    have hle : X ≤ t (arc a).2 := htop _ _ ⟨haX.1, h2, by omega⟩
    exact h.2 _ (mem_image_of_mem _ (mem_univ (arc a).2)) ((hind _ _).2 ⟨hle.1 haX.1, hle.2 haX.2⟩)

/-- all maximal independent subsets have maximum size -/
lemma max_card {F A G : Finset Z} (hF : I arc κ q F) (hFA : F ⊆ A)
    (hmax : ∀ a ∈ A, a ∉ F → ¬ I arc κ q (insert a F)) (hG : I arc κ q G) (hGA : G ⊆ A) : G.card ≤ F.card := by
  obtain ⟨P, hP, h⟩ := exists_part hF hFA hmax
  have := le_val hG hGA hP
  rw [← h] at this
  exact_mod_cast this

omit [Fintype V] in
/-- extension to a maximal independent subset -/
lemma extend {F A : Finset Z} (hF : I arc κ q F) (hFA : F ⊆ A) :
    ∃ G, F ⊆ G ∧ G ⊆ A ∧ I arc κ q G ∧ ∀ a ∈ A, a ∉ G → ¬ I arc κ q (insert a G) := by
  classical
  obtain ⟨G, hG, hm⟩ := exists_max_image (A.powerset.filter fun G => F ⊆ G ∧ I arc κ q G) card
    ⟨F, mem_filter.2 ⟨mem_powerset.2 hFA, Subset.refl _, hF⟩⟩
  simp only [mem_filter, mem_powerset] at hG hm
  refine ⟨G, hG.2.1, hG.1, hG.2.2, fun a ha haG hI => ?_⟩
  have := hm (insert a G) ⟨insert_subset ha hG.1, hG.2.1.trans (subset_insert _ _), hI⟩
  rw [card_insert_of_notMem haG] at this
  omega

omit [Fintype V] [DecidableEq Z] in
lemma I_empty (hκ : 1 ≤ κ) : I arc κ q (∅ : Finset Z) := by
  intro X h1 h2
  have h3 : (1 : ℤ) ≤ X.1.card := by exact_mod_cast h1.card_pos
  have h4 : (X.1.card : ℤ) ≤ X.2.card := by exact_mod_cast card_le_card h2
  simp only [cnt, filter_empty, card_empty, g, Nat.cast_zero]
  have : (0 : ℤ) ≤ (κ : ℤ) * ((X.1.card : ℤ) - 1) := mul_nonneg (by positivity) (by linarith)
  exact mul_nonneg (by positivity) (by linarith)

open Classical in
/-- rank as a natural number -/
noncomputable def rk (arc : Z → V × V) (κ q : ℕ) (A : Finset Z) : ℕ := (A.powerset.filter (I arc κ q)).sup card

omit [Fintype V] [DecidableEq Z] in
lemma le_rk {F A : Finset Z} (hF : I arc κ q F) (hFA : F ⊆ A) : F.card ≤ rk arc κ q A := by
  classical
  exact le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 hFA, hF⟩)

lemma rk_eq {F A : Finset Z} (hF : I arc κ q F) (hFA : F ⊆ A)
    (hmax : ∀ a ∈ A, a ∉ F → ¬ I arc κ q (insert a F)) : rk arc κ q A = F.card := by
  classical
  refine le_antisymm (Finset.sup_le fun G hG => ?_) (le_rk hF hFA)
  simp only [mem_filter, mem_powerset] at hG
  exact max_card hF hFA hmax hG.2 hG.1

/-- the count matroid -/
noncomputable def rankFn (arc : Z → V × V) (q : ℕ) (hκ : 1 ≤ κ) : RankFn Z where
  r A := rk arc κ q A
  empty := by
    obtain ⟨F, _, h2, h3, h4⟩ := extend (I_empty (arc := arc) (q := q) hκ) (Subset.refl ∅)
    rw [rk_eq h3 h2 h4, subset_empty.1 h2]; rfl
  mono := by
    intro A B hAB
    obtain ⟨F, _, h2, h3, h4⟩ := extend (I_empty (arc := arc) (q := q) hκ) (empty_subset A)
    rw [rk_eq h3 h2 h4]
    exact_mod_cast le_rk h3 (h2.trans hAB)
  submod := by
    intro A B
    obtain ⟨F, _, h2, h3, h4⟩ := extend (I_empty (arc := arc) (q := q) hκ) (empty_subset (A ∩ B))
    obtain ⟨G, g1, g2, g3, g4⟩ := extend h3 (h2.trans (inter_subset_left.trans subset_union_left))
    rw [rk_eq h3 h2 h4, rk_eq g3 g2 g4]
    have hA := le_rk (I_mono (inter_subset_left (s₂ := A)) g3) inter_subset_right
    have hB := le_rk (I_mono (inter_subset_left (s₂ := B)) g3) inter_subset_right
    have hu : (G ∩ A) ∪ (G ∩ B) = G := by
      rw [← inter_union_distrib_left]; exact inter_eq_left.2 g2
    have hi : F.card ≤ ((G ∩ A) ∩ (G ∩ B)).card := by
      apply card_le_card
      intro a ha
      have := mem_inter.1 (h2 ha)
      simp [g1 ha, this.1, this.2]
    have := card_inter_add_card_union (G ∩ A) (G ∩ B)
    rw [hu] at this
    omega
  single := by
    intro e
    obtain ⟨F, _, h2, h3, h4⟩ := extend (I_empty (arc := arc) (q := q) hκ) (empty_subset {e})
    rw [rk_eq h3 h2 h4]
    exact_mod_cast card_le_card h2

end CountM

/-- **Lemma 1.** For `κ ≥ 1`, `q ≥ 1` and any finite set `Z` of elements lying over arcs (`arc : Z → V × V`; parallel copies allowed) there is a
matroid rank function whose independent sets `F` satisfy `|F ∩ I(S,W)| ≤ q (κ(|S|-1) + |W|)` for all bisets, and whose rank is given by a
min formula: every `A` has a partition `P` of `V` into bisets with `ρ(A) = q ∑ f(X) + #{a ∈ A : a induced by no X ∈ P}`. -/
theorem count_matroid {Z : Type*} [Fintype Z] [DecidableEq Z] (arc : Z → V × V) {κ q : ℕ} (hκ : 1 ≤ κ) (hq : 1 ≤ q) :
    ∃ ρ : RankFn Z,
      (∀ F : Finset Z, ρ.Indep F → ∀ S W : Finset V, S.Nonempty → Disjoint S W →
        ((F.filter fun a => Ind S W (arc a)).card : ℤ) ≤ q * bf κ S W) ∧
      (∀ A : Finset Z, ∃ P : Finset (Finset V × Finset V), IsPart P ∧
        ρ.r A = q * ∑ X ∈ P, bf κ X.1 X.2 + ((A.filter fun a => ∀ X ∈ P, ¬ Ind X.1 X.2 (arc a)).card : ℤ)) ∧
      (∀ A : Finset Z, ∀ S W : Finset V, S.Nonempty → Disjoint S W → (∀ a ∈ A, Ind S W (arc a)) → ρ.r A ≤ q * bf κ S W) := by
  refine ⟨CountM.rankFn arc q hκ, ?_, ?_, ?_⟩
  · intro F hF S W hS hd
    obtain ⟨G, _, h2, h3, h4⟩ := CountM.extend (CountM.I_empty (arc := arc) (q := q) hκ) (empty_subset F)
    have h := hF F
    change _ ≤ ((CountM.rk arc κ q F : ℕ) : ℤ) at h
    rw [CountM.rk_eq h3 h2 h4, inter_self] at h
    have : G = F := eq_of_subset_of_card_le h2 (by exact_mod_cast h)
    subst this
    exact CountM.I_bf h3 S W hS hd
  · intro A
    obtain ⟨G, _, h2, h3, h4⟩ := CountM.extend (CountM.I_empty (arc := arc) (q := q) hκ) (empty_subset A)
    obtain ⟨P, hP, h⟩ := CountM.exists_part h3 h2 h4
    refine ⟨P, hP, ?_⟩
    change ((CountM.rk arc κ q A : ℕ) : ℤ) = _
    rw [CountM.rk_eq h3 h2 h4]
    exact h
  · intro A S W hS hd hA
    obtain ⟨G, _, h2, h3, h4⟩ := CountM.extend (CountM.I_empty (arc := arc) (q := q) hκ) (empty_subset A)
    change ((CountM.rk arc κ q A : ℕ) : ℤ) ≤ _
    rw [CountM.rk_eq h3 h2 h4]
    have h := CountM.I_bf h3 S W hS hd
    rwa [filter_true_of_mem fun a ha => hA a (h2 ha)] at h

end Lin
