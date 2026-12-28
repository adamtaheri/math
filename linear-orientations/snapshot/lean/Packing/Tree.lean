import Packing.Good

/-! # Counting along an abstract refinement sequence (no graphs) -/

open Finset

namespace Packing

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Hier

theorem refine_le (T : Hier V) {i i' : ℕ} (h : i ≤ i') : ∀ D ∈ T.P i', ∃ X ∈ T.P i, D ⊆ X := by
  induction i', h using Nat.le_induction with
  | base => exact fun D hD => ⟨D, hD, Subset.rfl⟩
  | succ n _ ih =>
    intro D hD
    obtain ⟨Y, hY, hDY⟩ := T.refine n D hD
    obtain ⟨X, hX, hYX⟩ := ih Y hY
    exact ⟨X, hX, hDY.trans hYX⟩

theorem tree_two (T : Hier V) {i : ℕ} {D : Finset V} (hD : D ∈ T.P i) : 2 ≤ D.card := (T.forest i).1 D hD

theorem tree_ne (T : Hier V) {i : ℕ} {D : Finset V} (hD : D ∈ T.P i) : D.Nonempty :=
  card_pos.1 (by have := T.tree_two hD; omega)

/-- laminarity: a finer member sharing two vertices with a coarser one is inside it -/
theorem tree_lam (T : Hier V) {i j : ℕ} (h : i ≤ j) {X D : Finset V} (hX : X ∈ T.P i) (hD : D ∈ T.P j)
    (h2 : 2 ≤ (D ∩ X).card) : D ⊆ X := by
  obtain ⟨Y, hY, hDY⟩ := T.refine_le h D hD
  have : Y = X := (T.forest i).eq_of_inter hY hX (h2.trans (card_le_card (inter_subset_inter_right hDY)))
  exact this ▸ hDY

theorem tree_lam_sub (T : Hier V) {i j : ℕ} (h : i ≤ j) {X D E : Finset V} (hX : X ∈ T.P i) (hD : D ∈ T.P j)
    (h2 : 2 ≤ E.card) (h3 : E ⊆ D) (h4 : E ⊆ X) : D ⊆ X :=
  T.tree_lam h hX hD (h2.trans (card_le_card (subset_inter h3 h4)))

theorem tree_eq (T : Hier V) {i : ℕ} {X D E : Finset V} (hX : X ∈ T.P i) (hD : D ∈ T.P i)
    (h2 : 2 ≤ E.card) (h3 : E ⊆ D) (h4 : E ⊆ X) : D = X :=
  (T.forest i).eq_of_inter hD hX (h2.trans (card_le_card (subset_inter h3 h4)))

omit [Fintype V] in
theorem tree_mem_inside {F : Finset (Finset V)} {X D : Finset V} : D ∈ inside F X ↔ D ∈ F ∧ D ⊆ X := by
  simp [inside]

theorem tree_mem_iso {F : Finset (Finset V)} {X : Finset V} {x : V} :
    x ∈ iso F X ↔ x ∈ X ∧ ∀ D ∈ F, D ⊆ X → x ∉ D := by
  simp [iso, inside]

theorem tree_iso_sub (F : Finset (Finset V)) (X : Finset V) : iso F X ⊆ X := filter_subset _ _

theorem tree_rho_pos (T : Hier V) (N : ℕ) {D : Finset V} (hD : D.Nonempty) : 1 ≤ T.rho N D := by
  obtain ⟨x, hx⟩ := hD
  unfold rho pieces
  by_cases h : x ∈ iso (T.P N) D
  · have := card_pos.2 ⟨x, h⟩; omega
  · rw [tree_mem_iso] at h
    push Not at h
    obtain ⟨E, hE, hED, -⟩ := h hx
    have := card_pos.2 ⟨E, tree_mem_inside.2 ⟨hE, hED⟩⟩; omega

/-- NODE LEMMA -/
theorem tree_node (T : Hier V) {N i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) {X : Finset V} (hX : X ∈ T.P i) :
    ∑ D ∈ inside (T.P j) X, T.rho N D + X.card ≤ T.rho N X + ∑ D ∈ inside (T.P j) X, D.card := by
  have h1 : ∑ D ∈ inside (T.P j) X, (inside (T.P N) D).card ≤ (inside (T.P N) X).card := by
    rw [← card_biUnion]
    · apply card_le_card
      intro E hE
      simp only [mem_biUnion, tree_mem_inside] at hE ⊢
      obtain ⟨D, ⟨_, hD⟩, hE, hED⟩ := hE
      exact ⟨hE, hED.trans hD⟩
    · intro D hD D' hD' hne
      refine Finset.disjoint_left.2 ?_
      intro E hE hE'
      rw [mem_coe, tree_mem_inside] at hD hD'
      rw [tree_mem_inside] at hE hE'
      exact hne (T.tree_eq hD'.1 hD.1 (T.tree_two hE.1) hE.2 hE'.2)
  have h2 : (X \ iso (T.P N) X).card ≤ ∑ D ∈ inside (T.P j) X, (D \ iso (T.P N) D).card := by
    refine le_trans (card_le_card ?_) card_biUnion_le
    intro x hx
    rw [mem_sdiff, tree_mem_iso] at hx
    obtain ⟨hxX, hx⟩ := hx
    push Not at hx
    obtain ⟨E, hE, hEX, hxE⟩ := hx hxX
    obtain ⟨D, hD, hED⟩ := T.refine_le hj E hE
    simp only [mem_biUnion, tree_mem_inside, mem_sdiff, tree_mem_iso]
    exact ⟨D, ⟨hD, T.tree_lam_sub hij hX hD (T.tree_two hE) hED hEX⟩, hED hxE, fun h => h.2 E hE hED hxE⟩
  have h3 : ∀ Y : Finset V, (Y \ iso (T.P N) Y).card + (iso (T.P N) Y).card = Y.card :=
    fun Y => card_sdiff_add_card_eq_card (tree_iso_sub _ _)
  have h4 : ∑ D ∈ inside (T.P j) X, D.card =
      ∑ D ∈ inside (T.P j) X, (D \ iso (T.P N) D).card + ∑ D ∈ inside (T.P j) X, (iso (T.P N) D).card := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun D _ => (h3 D).symm
  have h5 : ∑ D ∈ inside (T.P j) X, T.rho N D =
      ∑ D ∈ inside (T.P j) X, (inside (T.P N) D).card + ∑ D ∈ inside (T.P j) X, (iso (T.P N) D).card := by
    rw [← sum_add_distrib]; rfl
  have h6 : T.rho N X = (inside (T.P N) X).card + (iso (T.P N) X).card := rfl
  have h7 := h3 X
  omega

theorem tree_cover (F : Finset (Finset V)) (X : Finset V) :
    ((inside F X).biUnion id).card + (iso F X).card = X.card := by
  have : (inside F X).biUnion id = X \ iso F X := by
    ext x
    simp only [mem_biUnion, tree_mem_inside, mem_sdiff, tree_mem_iso, id]
    constructor
    · rintro ⟨D, ⟨hD, hDX⟩, hx⟩
      exact ⟨hDX hx, fun h => h.2 D hD hDX hx⟩
    · rintro ⟨hx, h⟩
      push Not at h
      obtain ⟨D, hD, hDX, hxD⟩ := h hx
      exact ⟨D, ⟨hD, hDX⟩, hxD⟩
  rw [this]
  exact card_sdiff_add_card_eq_card (tree_iso_sub _ _)

theorem tree_node_leaf (T : Hier V) {N i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) {X : Finset V} (hX : X ∈ T.P i)
    (hne : (inside (T.P j) X).Nonempty) :
    ∑ D ∈ inside (T.P j) X, T.rho N D + (iso (T.P j) X).card + 1 ≤ T.rho N X + (inside (T.P j) X).card := by
  have h1 := T.tree_node hij hj hX
  have h2 := (T.forest j).2 (inside (T.P j) X) (filter_subset _ _) hne
  have h3 := tree_cover (T.P j) X
  omega

/-- the node lemma for a nonempty subfamily of the kids -/
theorem tree_node_sub (T : Hier V) {N i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) {X : Finset V} (hX : X ∈ T.P i)
    {B : Finset (Finset V)} (hB : B ⊆ inside (T.P j) X) (hne : B.Nonempty) :
    ∑ D ∈ B, T.rho N D + 1 ≤ T.rho N X + B.card := by
  have h1 := T.tree_node_leaf hij hj hX (hne.mono hB)
  have h2 := sum_sdiff (f := fun D => T.rho N D) hB
  have h3 : (inside (T.P j) X \ B).card ≤ ∑ D ∈ inside (T.P j) X \ B, T.rho N D := by
    rw [card_eq_sum_ones]
    refine sum_le_sum fun D hD => T.tree_rho_pos N (T.tree_ne (i := j) ?_)
    exact (tree_mem_inside.1 (mem_sdiff.1 hD).1).1
  have h4 := card_sdiff_add_card_eq_card hB
  omega

theorem tree_rho_mono (T : Hier V) {N i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) {X D : Finset V} (hX : X ∈ T.P i)
    (hD : D ∈ T.P j) (hDX : D ⊆ X) : T.rho N D ≤ T.rho N X := by
  have := T.tree_node_sub hij hj hX (B := {D}) (singleton_subset_iff.2 (tree_mem_inside.2 ⟨hD, hDX⟩))
    (singleton_nonempty D)
  simpa using this

/-- A quantity that is zero on the last level, and is bounded by its values on the kids plus the number of leaves,
is at most `2 rho - 2`. -/
theorem tree_induct (T : Hier V) (N : ℕ) (g : ℕ → Finset V → ℕ) (h0 : ∀ X ∈ T.P N, g N X = 0)
    (hs : ∀ i < N, ∀ X ∈ T.P i, g i X ≤ ∑ D ∈ inside (T.P (i + 1)) X, g (i + 1) D + (iso (T.P (i + 1)) X).card)
    {i : ℕ} (hi : i ≤ N) : ∀ X ∈ T.P i, g i X + 2 ≤ 2 * T.rho N X := by
  induction hi using Nat.decreasingInduction with
  | self =>
    intro X hX
    have := T.tree_rho_pos N (T.tree_ne hX)
    have := h0 X hX
    omega
  | of_succ i hi ih =>
    intro X hX
    have h1 := hs i hi X hX
    rcases (inside (T.P (i + 1)) X).eq_empty_or_nonempty with he | hne
    · have h2 := T.tree_node (Nat.le_succ i) hi hX
      have h3 := tree_cover (T.P (i + 1)) X
      have h4 := T.tree_two hX
      rw [Nat.succ_eq_add_one, he] at h2
      rw [he] at h1 h3
      simp only [sum_empty, biUnion_empty, card_empty] at h1 h2 h3
      omega
    · have h2 := T.tree_node_leaf (Nat.le_succ i) hi hX hne
      have h3 : ∑ D ∈ inside (T.P (i + 1)) X, (g (i + 1) D + 2) ≤ ∑ D ∈ inside (T.P (i + 1)) X, 2 * T.rho N D :=
        sum_le_sum fun D hD => ih D (tree_mem_inside.1 hD).1
      rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at h3
      simp only [Nat.succ_eq_add_one] at h2
      omega

open Classical in
/-- vertices outside `J` isolated inside `X` at a level `≥ i` -/
noncomputable def tree_dr (T : Hier V) (N : ℕ) (J : Finset V) (i : ℕ) (X : Finset V) : Finset V :=
  univ.filter fun x => x ∉ J ∧ ∃ i', i ≤ i' ∧ i' < N ∧ ∃ A ∈ T.P i', A ⊆ X ∧ x ∈ iso (T.P (i' + 1)) A

theorem tree_dr_last (T : Hier V) (N : ℕ) (J X : Finset V) : (T.tree_dr N J N X).card = 0 := by
  classical
  rw [card_eq_zero, tree_dr, filter_eq_empty_iff]
  rintro x - ⟨-, i', h1, h2, -⟩
  omega

theorem tree_dr_step (T : Hier V) (N : ℕ) (J : Finset V) {i : ℕ} {X : Finset V} (hX : X ∈ T.P i) :
    (T.tree_dr N J i X).card ≤ ∑ D ∈ inside (T.P (i + 1)) X, (T.tree_dr N J (i + 1) D).card +
      (iso (T.P (i + 1)) X \ J).card := by
  refine le_trans (card_le_card (t := (inside (T.P (i + 1)) X).biUnion (T.tree_dr N J (i + 1)) ∪
    (iso (T.P (i + 1)) X \ J)) ?_) ((card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _))
  intro x hx
  simp only [tree_dr, mem_filter, mem_univ, true_and, mem_union, mem_biUnion, mem_sdiff] at hx ⊢
  obtain ⟨hJ, i', h1, h2, A, hA, hAX, hxA⟩ := hx
  rcases h1.eq_or_lt with rfl | h1
  · right
    have : A = X := T.tree_eq hX hA (T.tree_two hA) Subset.rfl hAX
    exact ⟨this ▸ hxA, hJ⟩
  · left
    obtain ⟨D, hD, hAD⟩ := T.refine_le (Nat.succ_le_of_lt h1) A hA
    exact ⟨D, tree_mem_inside.2 ⟨hD, T.tree_lam_sub (Nat.le_succ i) hX hD (T.tree_two hA) hAD hAX⟩, hJ,
      i', h1, h2, A, hA, hAD, hxA⟩

/-- **Lemma T.** At most `2 rho(D) - 2` vertices get isolated inside a member `D`. -/
theorem drops_card (T : Hier V) (N : ℕ) {i : ℕ} (hi : i ≤ N) {D : Finset V} (hD : D ∈ T.P i) [DecidablePred (T.Drops N D)] :
    (univ.filter (T.Drops N D)).card + 2 ≤ 2 * T.rho N D := by
  have h := T.tree_induct N (fun i X => (T.tree_dr N ∅ i X).card) (fun X _ => T.tree_dr_last N ∅ X)
    (fun i _ X hX => by simpa using T.tree_dr_step N ∅ hX) hi D hD
  refine le_trans (Nat.add_le_add_right (card_le_card ?_) 2) h
  intro x hx
  simp only [mem_filter, mem_univ, true_and, tree_dr, notMem_empty, not_false_eq_true] at hx ⊢
  obtain ⟨i', h2, A, hA, hAD, hxA⟩ := hx
  refine ⟨i', ?_, h2, A, hA, hAD, hxA⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨E, hE, hDE⟩ := T.refine_le (Nat.succ_le_of_lt hlt) D hD
  have hEA : E ⊆ A := T.tree_lam_sub (Nat.le_succ i') hA hE (T.tree_two hA) (hAD.trans hDE) Subset.rfl
  exact (tree_mem_iso.1 hxA).2 E hE hEA (hDE (hAD (tree_mem_iso.1 hxA).1))

/-! ### charged pairs -/

/-- `hv i X x` is a kid of `X` containing `x` with largest `rho` -/
def TreeHeavy (T : Hier V) (N : ℕ) (hv : ℕ → Finset V → V → Finset V) : Prop :=
  ∀ i X x, (∃ D ∈ inside (T.P (i + 1)) X, x ∈ D) → hv i X x ∈ inside (T.P (i + 1)) X ∧ x ∈ hv i X x ∧
    ∀ D ∈ inside (T.P (i + 1)) X, x ∈ D → T.rho N D ≤ T.rho N (hv i X x)

theorem tree_exists_heavy (T : Hier V) (N : ℕ) : ∃ hv, T.TreeHeavy N hv := by
  have : ∀ i X x, ∃ H : Finset V, (∃ D ∈ inside (T.P (i + 1)) X, x ∈ D) → H ∈ inside (T.P (i + 1)) X ∧ x ∈ H ∧
      ∀ D ∈ inside (T.P (i + 1)) X, x ∈ D → T.rho N D ≤ T.rho N H := by
    intro i X x
    by_cases h : ∃ D ∈ inside (T.P (i + 1)) X, x ∈ D
    · obtain ⟨D, hD, hx⟩ := h
      obtain ⟨H, hH, hmax⟩ := exists_max_image ((inside (T.P (i + 1)) X).filter (x ∈ ·)) (T.rho N)
        ⟨D, mem_filter.2 ⟨hD, hx⟩⟩
      rw [mem_filter] at hH
      exact ⟨H, fun _ => ⟨hH.1, hH.2, fun E hE hxE => hmax E (mem_filter.2 ⟨hE, hxE⟩)⟩⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose hv h using this
  exact ⟨hv, h⟩

open Classical in
/-- charged pairs at levels `≥ i` inside `X`, with `rho > q` or not required (`q = 0`) -/
noncomputable def tree_ch (T : Hier V) (N : ℕ) (hv : ℕ → Finset V → V → Finset V) (q i : ℕ) (X : Finset V) :
    Finset (V × Finset V) :=
  univ.filter fun s => s.1 ∈ T.I N ∧ s.1 ∈ s.2 ∧ q < T.rho N s.2 ∧ s.2 ⊆ X ∧
    ∃ i', i ≤ i' ∧ i' < N ∧ s.2 ∈ T.P (i' + 1) ∧ ∃ Y ∈ T.P i', s.2 ⊆ Y ∧ s.2 ≠ hv i' Y s.1

/-- pairs charged at `X` itself with the kid in `B` and the vertex in `J` -/
def tree_new (hv : ℕ → Finset V → V → Finset V) (i : ℕ) (X J : Finset V) (B : Finset (Finset V)) :
    Finset (V × Finset V) :=
  (J ×ˢ B).filter fun s => s.1 ∈ s.2 ∧ s.2 ≠ hv i X s.1

omit [Fintype V] in
theorem tree_new_card (hv : ℕ → Finset V → V → Finset V) (i : ℕ) (X J : Finset V) (B : Finset (Finset V))
    (h : ∀ x ∈ J, (∃ D ∈ B, x ∈ D) → hv i X x ∈ B ∧ x ∈ hv i X x) :
    (tree_new hv i X J B).card + (J ∩ B.biUnion id).card ≤ ∑ D ∈ B, (J ∩ D).card := by
  have h1 : ((J ×ˢ B).filter fun s => s.1 ∈ s.2).card = ∑ D ∈ B, (J ∩ D).card := by
    rw [card_filter, sum_product_right]
    refine sum_congr rfl fun D _ => ?_
    rw [← card_filter, filter_mem_eq_inter]
  have h2 : ((J ∩ B.biUnion id).image fun x => (x, hv i X x)).card = (J ∩ B.biUnion id).card :=
    card_image_of_injective _ fun a b hab => (Prod.mk.inj hab).1
  rw [← h1, ← h2, ← card_union_of_disjoint]
  · apply card_le_card
    intro s hs
    rw [mem_union, mem_image] at hs
    rcases hs with hs | ⟨x, hx, rfl⟩
    · rw [tree_new, mem_filter] at hs
      exact mem_filter.2 ⟨hs.1, hs.2.1⟩
    · rw [mem_inter, mem_biUnion] at hx
      obtain ⟨a, b⟩ := h x hx.1 hx.2
      exact mem_filter.2 ⟨mem_product.2 ⟨hx.1, a⟩, b⟩
  · rw [Finset.disjoint_left]
    intro s hs hs'
    obtain ⟨x, -, rfl⟩ := mem_image.1 hs'
    exact (mem_filter.1 hs).2.2 rfl

theorem tree_ch_last (T : Hier V) (N : ℕ) (hv : ℕ → Finset V → V → Finset V) (q : ℕ) (X : Finset V) :
    (T.tree_ch N hv q N X).card = 0 := by
  classical
  rw [card_eq_zero, tree_ch, filter_eq_empty_iff]
  rintro x - ⟨-, -, -, -, i', h1, h2, -⟩
  omega

theorem tree_ch_step (T : Hier V) (N : ℕ) (hv : ℕ → Finset V → V → Finset V) (q : ℕ) {i : ℕ}
    {X : Finset V} (hX : X ∈ T.P i) :
    (T.tree_ch N hv q i X).card ≤
      ∑ D ∈ (inside (T.P (i + 1)) X).filter (q < T.rho N ·), (T.tree_ch N hv q (i + 1) D).card +
      (tree_new hv i X (T.I N) ((inside (T.P (i + 1)) X).filter (q < T.rho N ·))).card := by
  refine le_trans (card_le_card (t := ((inside (T.P (i + 1)) X).filter (q < T.rho N ·)).biUnion
    (T.tree_ch N hv q (i + 1)) ∪ _) ?_) ((card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _))
  rintro ⟨x, D⟩ hx
  simp only [tree_ch, tree_new, mem_filter, mem_univ, true_and, mem_union, mem_biUnion, mem_product,
    tree_mem_inside] at hx ⊢
  obtain ⟨hxI, hxD, hq, hDX, i', h1, h2, hD, Y, hY, hDY, hne⟩ := hx
  rcases h1.eq_or_lt with rfl | h1
  · right
    have : Y = X := T.tree_eq hX hY (T.tree_two hD) hDY hDX
    subst this
    exact ⟨⟨hxI, ⟨hD, hDX⟩, hq⟩, hxD, hne⟩
  · left
    obtain ⟨E, hE, hDE⟩ := T.refine_le (show i + 1 ≤ i' + 1 by omega) D hD
    have hEX := T.tree_lam_sub (Nat.le_succ i) hX hE (T.tree_two hD) hDE hDX
    have := T.tree_rho_mono (N := N) (show i + 1 ≤ i' + 1 by omega) (by omega) hE hD hDE
    exact ⟨E, ⟨⟨hE, hEX⟩, by omega⟩, hxI, hxD, hq, hDE, i', h1, h2, hD, Y, hY, hDY, hne⟩

theorem tree_count (T : Hier V) (N : ℕ) {hv : ℕ → Finset V → V → Finset V} (hh : T.TreeHeavy N hv) :
    (T.tree_ch N hv 0 0 univ).card + (T.I N).card + (T.special N).card + 2 ≤ 2 * T.rho N univ := by
  have h := T.tree_induct N
    (fun i X => (T.tree_ch N hv 0 i X).card + (T.I N ∩ X).card + (T.tree_dr N (T.I N) i X).card) ?_ ?_
    (Nat.zero_le N) univ (by rw [T.zero]; exact mem_singleton_self _)
  · have e : T.special N = T.tree_dr N (T.I N) 0 univ := by
      ext v
      simp [special, tree_dr, Drops]
    rw [e]
    simpa using h
  · intro X hX
    have h1 := T.tree_ch_last N hv 0 X
    have h2 := T.tree_dr_last N (T.I N) X
    have h3 : T.I N ∩ X = ∅ := by
      ext x
      simp only [mem_inter, notMem_empty, iff_false, I, tree_mem_iso]
      exact fun h => h.1.2 X hX (subset_univ _) h.2
    show _ + _ + _ = 0
    rw [h1, h2, h3, card_empty]
  · intro i hi X hX
    have h1 := T.tree_ch_step N hv 0 hX
    have h2 := T.tree_dr_step N (T.I N) hX
    have hf : (inside (T.P (i + 1)) X).filter (0 < T.rho N ·) = inside (T.P (i + 1)) X :=
      filter_true_of_mem fun D hD => T.tree_rho_pos N (T.tree_ne (tree_mem_inside.1 hD).1)
    rw [hf] at h1
    have h3 := tree_new_card hv i X (T.I N) (inside (T.P (i + 1)) X)
      fun x _ hx => ⟨(hh i X x hx).1, (hh i X x hx).2.1⟩
    have h4 : (T.I N ∩ X).card ≤ (T.I N ∩ (inside (T.P (i + 1)) X).biUnion id).card +
        (iso (T.P (i + 1)) X ∩ T.I N).card := by
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      intro x hx
      rw [mem_inter] at hx
      by_cases hl : x ∈ iso (T.P (i + 1)) X
      · exact mem_union_right _ (mem_inter.2 ⟨hl, hx.1⟩)
      · refine mem_union_left _ (mem_inter.2 ⟨hx.1, ?_⟩)
        rw [tree_mem_iso] at hl
        push Not at hl
        obtain ⟨D, hD, hDX, hxD⟩ := hl hx.2
        exact mem_biUnion.2 ⟨D, tree_mem_inside.2 ⟨hD, hDX⟩, hxD⟩
    have h5 := card_sdiff_add_card_inter (iso (T.P (i + 1)) X) (T.I N)
    simp only [sum_add_distrib]
    omega

theorem tree_big (T : Hier V) (N : ℕ) {hv : ℕ → Finset V → V → Finset V} (hh : T.TreeHeavy N hv) (p : ℕ)
    {i : ℕ} (hi : i ≤ N) : ∀ X ∈ T.P i, p < T.rho N X → p * (T.tree_ch N hv p i X).card + p + 1 ≤ T.rho N X := by
  induction hi using Nat.decreasingInduction with
  | self =>
    intro X hX hp
    rw [T.tree_ch_last]
    omega
  | of_succ i hi ih =>
    intro X hX hp
    have h1 := T.tree_ch_step N hv p hX
    set B := (inside (T.P (i + 1)) X).filter (p < T.rho N ·) with hBdef
    have hBs : B ⊆ inside (T.P (i + 1)) X := filter_subset _ _
    rcases B.eq_empty_or_nonempty with he | hne
    · rw [he] at h1
      have : (T.tree_ch N hv p i X).card = 0 := by simpa [tree_new] using h1
      rw [this]
      omega
    · have h2 := T.tree_node_sub (Nat.le_succ i) hi hX hBs hne
      have h3 := (T.forest (i + 1)).2 B (hBs.trans (filter_subset _ _)) hne
      have h4 := tree_new_card hv i X univ B (by
        rintro x - ⟨D, hD, hxD⟩
        rw [hBdef, mem_filter] at hD
        obtain ⟨a, b, c⟩ := hh i X x ⟨D, hD.1, hxD⟩
        exact ⟨mem_filter.2 ⟨a, hD.2.trans_le (c D hD.1 hxD)⟩, b⟩)
      have h5 : (tree_new hv i X (T.I N) B).card ≤ (tree_new hv i X univ B).card :=
        card_le_card (filter_subset_filter _ (product_subset_product (subset_univ _) Subset.rfl))
      simp only [univ_inter] at h4
      have h6 : (tree_new hv i X (T.I N) B).card + 1 ≤ B.card := by omega
      have h7 : ∑ D ∈ B, (p * (T.tree_ch N hv p (i + 1) D).card + (p + 1)) ≤ ∑ D ∈ B, T.rho N D := by
        refine sum_le_sum fun D hD => ?_
        have h := mem_filter.1 hD
        exact ih D (tree_mem_inside.1 h.1).1 h.2
      rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at h7
      have h8 := Nat.mul_le_mul_left p h1
      have h9 := Nat.mul_le_mul_left p h6
      rw [mul_add] at h8 h9
      rw [mul_add, mul_comm B.card p] at h7
      omega

/-- two incomparable members containing `x ∈ I` are separated by a charged pair -/
theorem tree_sep (T : Hier V) (N : ℕ) (hv : ℕ → Finset V → V → Finset V) {x : V} (hxI : x ∈ T.I N)
    {A A' : Finset V} (hxA : x ∈ A) (hxA' : x ∈ A') {a a' : ℕ} (haa : a ≤ a') (ha : a' ≤ N) (hA : A ∈ T.P a)
    (hA' : A' ∈ T.P a') (hn : ¬ A' ⊆ A) :
    ∃ K, (x, K) ∈ T.tree_ch N hv 0 0 univ ∧ ((A ⊆ K ∧ ¬ A' ⊆ K) ∨ (A' ⊆ K ∧ ¬ A ⊆ K)) := by
  classical
  -- the first level where the two members are separated
  have hex : ∃ b, b ≤ a ∧ ¬ ∃ X ∈ T.P b, A ⊆ X ∧ A' ⊆ X := by
    refine ⟨a, le_rfl, ?_⟩
    rintro ⟨X, hX, h1, h2⟩
    have : X = A := T.tree_eq hA hX (T.tree_two hA) h1 Subset.rfl
    exact hn (this ▸ h2)
  obtain ⟨hb, hsep⟩ := Nat.find_spec hex
  have hmin := fun m => Nat.find_min hex (m := m)
  generalize Nat.find hex = b at hb hsep hmin
  cases b with
  | zero => exact absurd ⟨univ, by rw [T.zero]; exact mem_singleton_self _, subset_univ _, subset_univ _⟩ hsep
  | succ b =>
    have := hmin b (Nat.lt_succ_self b)
    simp only [not_and, not_not] at this
    obtain ⟨X, hX, hAX, hA'X⟩ := this (by omega)
    obtain ⟨K, hK, hAK⟩ := T.refine_le hb A hA
    obtain ⟨K', hK', hAK'⟩ := T.refine_le (hb.trans haa) A' hA'
    have hKX := T.tree_lam_sub (Nat.le_succ b) hX hK (T.tree_two hA) hAK hAX
    have hKX' := T.tree_lam_sub (Nat.le_succ b) hX hK' (T.tree_two hA') hAK' hA'X
    have h1 : ¬ A' ⊆ K := fun h => hsep ⟨K, hK, hAK, h⟩
    have h2 : ¬ A ⊆ K' := fun h => hsep ⟨K', hK', h, hAK'⟩
    have key : ∀ L ∈ T.P (b + 1), x ∈ L → L ⊆ X → L ≠ hv b X x → (x, L) ∈ T.tree_ch N hv 0 0 univ := by
      intro L hL hxL hLX hne
      rw [tree_ch, mem_filter]
      exact ⟨mem_univ _, hxI, hxL, T.tree_rho_pos N ⟨x, hxL⟩, subset_univ _, b, Nat.zero_le _, by omega, hL,
        X, hX, hLX, hne⟩
    by_cases hKh : K = hv b X x
    · refine ⟨K', key K' hK' (hAK' hxA') hKX' ?_, Or.inr ⟨hAK', h2⟩⟩
      rintro h
      exact h1 (hKh.trans h.symm ▸ hAK')
    · exact ⟨K, key K hK (hAK hxA) hKX hKh, Or.inl ⟨hAK, h1⟩⟩

/-- **Charged pairs.** `S`: the small charged pairs (`rho ≤ p`), `B`: the big charged pairs (`rho > p`) of the heavy/light
decomposition. The heavy/light choice does not depend on `p`, so the number of charged pairs with `rho > r` is at most
`rho univ / r` for every threshold `r`. -/
theorem exists_charged (T : Hier V) (N p : ℕ) :
    ∃ S B : Finset (V × Finset V),
      (∀ s ∈ S, s.1 ∈ T.I N ∧ s.1 ∈ s.2 ∧ T.rho N s.2 ≤ p ∧ ∃ i < N, s.2 ∈ T.P (i + 1)) ∧
      S.card + B.card + (T.I N).card + (T.special N).card + 2 ≤ 2 * T.rho N univ ∧
      (∀ s ∈ B, p < T.rho N s.2) ∧
      (∀ r, r * ((S ∪ B).filter fun s => r < T.rho N s.2).card ≤ T.rho N univ) ∧
      ∀ Tk : Finset (V × Finset V),
        (∀ t ∈ Tk, t.1 ∈ T.I N ∧ t.1 ∈ t.2 ∧ ∃ a ≤ N, t.2 ∈ T.P a) →
        (∀ t ∈ Tk, ∀ t' ∈ Tk, t ≠ t' → t.1 = t'.1 → ¬ t.2 ⊆ t'.2) →
        ∀ U ⊆ Tk, (∀ t ∈ U, ¬ ∃ s ∈ S, s.1 = t.1 ∧ t.2 ⊆ s.2) → U.card ≤ (T.I N).card + B.card := by
  classical
  obtain ⟨hv, hh⟩ := T.tree_exists_heavy N
  set C := T.tree_ch N hv 0 0 univ with hC
  have hCmem : ∀ s ∈ C, s.1 ∈ T.I N ∧ s.1 ∈ s.2 ∧ ∃ i < N, s.2 ∈ T.P (i + 1) := by
    intro s hs
    rw [hC, tree_ch, mem_filter] at hs
    obtain ⟨-, h1, h2, -, -, i, -, h3, h4, -⟩ := hs
    exact ⟨h1, h2, i, h3, h4⟩
  have hu : (univ : Finset V) ∈ T.P 0 := by rw [T.zero]; exact mem_singleton_self _
  refine ⟨C.filter fun s => T.rho N s.2 ≤ p, C.filter fun s => ¬ T.rho N s.2 ≤ p, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [mem_filter] at hs
    obtain ⟨h1, h2, h3⟩ := hCmem s hs.1
    exact ⟨h1, h2, hs.2, h3⟩
  · rw [card_filter_add_card_filter_not]
    exact T.tree_count N hh
  · exact fun s hs => not_le.1 (mem_filter.1 hs).2
  · intro r
    rw [filter_union_filter_not_eq]
    have hB : (C.filter fun s => r < T.rho N s.2) ⊆ T.tree_ch N hv r 0 univ := by
      intro s hs
      rw [mem_filter, hC, tree_ch, mem_filter] at hs
      rw [tree_ch, mem_filter]
      exact ⟨hs.1.1, hs.1.2.1, hs.1.2.2.1, hs.2, hs.1.2.2.2.2⟩
    rcases (C.filter fun s => r < T.rho N s.2).eq_empty_or_nonempty with he | ⟨s, hs⟩
    · rw [he]; simp
    · obtain ⟨i, hi, hsi⟩ := (hCmem s (mem_filter.1 hs).1).2.2
      have h1 := T.tree_rho_mono (N := N) (Nat.zero_le _) hi hu hsi (subset_univ _)
      have h2 := T.tree_big N hh r (Nat.zero_le N) univ hu (lt_of_lt_of_le (mem_filter.1 hs).2 h1)
      have h3 := Nat.mul_le_mul_left r (card_le_card hB)
      omega
  · intro Tk hTk hanti U hU hns
    -- the charged pairs above a token
    let ab : V × Finset V → Finset (V × Finset V) := fun t => C.filter fun s => s.1 = t.1 ∧ t.2 ⊆ s.2
    have hmin : ∀ t, ∃ s : V × Finset V, (ab t).Nonempty → s ∈ ab t ∧ ∀ s' ∈ ab t, s.2.card ≤ s'.2.card := by
      intro t
      by_cases h : (ab t).Nonempty
      · obtain ⟨s, h1, h2⟩ := exists_min_image (ab t) (fun s => s.2.card) h
        exact ⟨s, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨t, fun h' => absurd h' h⟩
    choose f hf using hmin
    have habs : ∀ t s, s ∈ ab t ↔ s ∈ C ∧ s.1 = t.1 ∧ t.2 ⊆ s.2 := fun t s => mem_filter
    let F : V × Finset V → V ⊕ (V × Finset V) := fun t => if (ab t).Nonempty then Sum.inr (f t) else Sum.inl t.1
    rw [← card_disjSum]
    refine card_le_card_of_injOn F ?_ ?_
    · intro t ht
      have ht' := hU ht
      simp only [F]
      rw [mem_coe]
      split_ifs with h
      · obtain ⟨h1, -⟩ := hf t h
        rw [habs] at h1
        rw [inr_mem_disjSum, mem_filter]
        exact ⟨h1.1, fun hle => hns t ht ⟨f t, mem_filter.2 ⟨h1.1, hle⟩, h1.2.1, h1.2.2⟩⟩
      · rw [inl_mem_disjSum]
        exact (hTk t ht').1
    · -- a separating charged pair above `t` but not above `t'` is impossible
      have sep : ∀ t ∈ Tk, ∀ t', t.1 = t'.1 → F t = F t' →
          ∀ K, (t.1, K) ∈ C → t.2 ⊆ K → ¬ t'.2 ⊆ K → False := by
        intro t ht t' h1 hFF K hK hsub hnsub
        have hKab : (t.1, K) ∈ ab t := (habs _ _).2 ⟨hK, rfl, hsub⟩
        have hn : (ab t).Nonempty := ⟨_, hKab⟩
        simp only [F, ite_eq_left hn] at hFF
        by_cases hn' : (ab t').Nonempty
        · rw [ite_eq_left hn'] at hFF
          have hff := Sum.inr.inj hFF
          obtain ⟨g1, g2⟩ := hf t hn
          obtain ⟨g3, -⟩ := hf t' hn'
          have g4 := g2 _ hKab
          rw [← hff, habs] at g3
          rw [habs] at g1
          obtain ⟨-, -, i, -, hi⟩ := hCmem _ g1.1
          obtain ⟨-, -, j, -, hj⟩ := hCmem _ hK
          obtain ⟨-, -, a, -, ha⟩ := hTk t ht
          have hsubK : (f t).2 ⊆ K := by
            rcases le_total (j + 1) (i + 1) with hle | hle
            · exact T.tree_lam_sub hle hj hi (T.tree_two ha) g1.2.2 hsub
            · have := T.tree_lam_sub hle hi hj (T.tree_two ha) hsub g1.2.2
              exact (eq_of_subset_of_card_le this g4).ge
          exact hnsub (g3.2.2.trans hsubK)
        · rw [ite_eq_right hn'] at hFF
          exact absurd hFF (by simp)
      intro t ht t' ht' hFF
      have ht := hU ht
      have ht' := hU ht'
      by_contra hne
      have h1 : t.1 = t'.1 := by
        have hFF' := hFF
        simp only [F] at hFF'
        split_ifs at hFF' with ha hb
        · have h2 := (hf t ha).1
          have h3 := (hf t' hb).1
          rw [habs] at h2 h3
          rw [← h2.2.1, ← h3.2.1, Sum.inr.inj hFF']
        · exact Sum.inl.inj hFF'
      have hn1 := hanti t ht t' ht' hne h1
      have hn2 := hanti t' ht' t ht (Ne.symm hne) h1.symm
      obtain ⟨hI, hxA, a, ha, hA⟩ := hTk t ht
      obtain ⟨hI', hxA', a', ha', hA'⟩ := hTk t' ht'
      have hfin : ∃ K, (t.1, K) ∈ C ∧ ((t.2 ⊆ K ∧ ¬ t'.2 ⊆ K) ∨ (t'.2 ⊆ K ∧ ¬ t.2 ⊆ K)) := by
        rcases le_total a a' with hle | hle
        · exact T.tree_sep N hv hI hxA (h1 ▸ hxA') hle ha' hA hA' hn2
        · obtain ⟨K, hK, h⟩ := T.tree_sep N hv hI (h1 ▸ hxA') hxA hle ha hA' hA hn1
          exact ⟨K, hK, h.symm⟩
      obtain ⟨K, hK, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := hfin
      · exact sep t ht t' h1 hFF K hK h2 h3
      · exact sep t' ht' t h1.symm hFF.symm K (h1 ▸ hK) h2 h3

end Hier
end Packing
