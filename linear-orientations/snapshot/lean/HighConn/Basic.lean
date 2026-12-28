import HighConn.Defs

/-! # c-connected sets, maximal c-connected sets -/

open Finset Packing

namespace HighConn

variable {V : Type*} [Fintype V] [DecidableEq V] {c M : ℕ}

theorem CC.mono {H H' : SimpleGraph V} (h : H ≤ H') {X : Finset V} (hX : CC c H X) : CC c H' X :=
  ⟨hX.1, fun A B hA hB hd hs hn => hX.2 A B hA hB hd hs fun a ha b hb hab => hn a ha b hb (h hab)⟩

/-- A small cut without edges does not split a `c`-connected set. -/
theorem bas_cut {H : SimpleGraph V} {X A B : Finset V} (hX : CC c H X) (hd : Disjoint A B)
    (hn : ∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b) (hc : (X \ (A ∪ B)).card < c) : ¬ ((A ∩ X).Nonempty ∧ (B ∩ X).Nonempty) := by
  rintro ⟨hA, hB⟩
  have := hX.2 (A ∩ X) (B ∩ X) hA hB (hd.mono inter_subset_left inter_subset_left)
    (union_subset inter_subset_right inter_subset_right)
    fun a ha b hb => hn a (mem_inter.1 ha).1 b (mem_inter.1 hb).1
  have h2 : X \ (A ∩ X ∪ B ∩ X) ⊆ X \ (A ∪ B) := by
    intro x hx
    simp only [mem_sdiff, mem_union, mem_inter] at hx ⊢
    tauto
  have := card_le_card h2
  omega

theorem CC.union {H : SimpleGraph V} {X Y : Finset V} (hX : CC c H X) (hY : CC c H Y) (h : c ≤ (X ∩ Y).card) :
    CC c H (X ∪ Y) := by
  refine ⟨hX.1.trans (card_le_card subset_union_left), fun A B hA hB hd hs hn => ?_⟩
  by_contra hlt
  push Not at hlt
  have hcX : (X \ (A ∪ B)).card < c := (card_le_card (sdiff_subset_sdiff subset_union_left Subset.rfl)).trans_lt hlt
  have hcY : (Y \ (A ∪ B)).card < c := (card_le_card (sdiff_subset_sdiff subset_union_right Subset.rfl)).trans_lt hlt
  have kX := bas_cut hX hd hn hcX
  have kY := bas_cut hY hd hn hcY
  obtain ⟨w, hw, hwC⟩ : ∃ w ∈ X ∩ Y, w ∈ A ∪ B := by
    by_contra hno
    push Not at hno
    have : X ∩ Y ⊆ X \ (A ∪ B) := fun x hx => mem_sdiff.2 ⟨(mem_inter.1 hx).1, hno x hx⟩
    have := card_le_card this
    omega
  rw [mem_inter] at hw
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have ha' := mem_union.1 (hs (mem_union_left _ ha))
  have hb' := mem_union.1 (hs (mem_union_right _ hb))
  rcases mem_union.1 hwC with hwA | hwB
  · rcases hb' with h1 | h1
    · exact kX ⟨⟨w, mem_inter.2 ⟨hwA, hw.1⟩⟩, ⟨b, mem_inter.2 ⟨hb, h1⟩⟩⟩
    · exact kY ⟨⟨w, mem_inter.2 ⟨hwA, hw.2⟩⟩, ⟨b, mem_inter.2 ⟨hb, h1⟩⟩⟩
  · rcases ha' with h1 | h1
    · exact kX ⟨⟨a, mem_inter.2 ⟨ha, h1⟩⟩, ⟨w, mem_inter.2 ⟨hwB, hw.1⟩⟩⟩
    · exact kY ⟨⟨a, mem_inter.2 ⟨ha, h1⟩⟩, ⟨w, mem_inter.2 ⟨hwB, hw.2⟩⟩⟩

/-- Goodness on `X` only depends on the edges inside `X`. -/
theorem CC.congr {H H' : SimpleGraph V} {X : Finset V} (h : ∀ u ∈ X, ∀ v ∈ X, H.Adj u v → H'.Adj u v) (hX : CC c H X) : CC c H' X :=
  ⟨hX.1, fun A B hA hB hd hs hn => hX.2 A B hA hB hd hs fun a ha b hb hab =>
    hn a ha b hb (h a (hs (mem_union_left _ ha)) b (hs (mem_union_right _ hb)) hab)⟩

theorem cc_univ_iff (hc : 1 ≤ c) (H : SimpleGraph V) : CC c H univ ↔ IsKConnected H c := by
  classical
  constructor
  · intro hH
    have hcard : c + 1 ≤ Fintype.card V := by simpa using hH.1
    refine ⟨hcard, fun W hW => ?_⟩
    have hne : ∃ x, x ∉ W := by
      by_contra hc
      push Not at hc
      have : W = univ := eq_univ_of_forall hc
      rw [this, card_univ] at hW
      omega
    obtain ⟨x0, hx0⟩ := hne
    have : Nonempty {v | v ∉ W} := ⟨⟨x0, hx0⟩⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    by_contra hr
    set A : Finset V := univ.filter fun x => ∃ h : x ∉ W, (H.induce {v | v ∉ W}).Reachable u ⟨x, h⟩ with hA
    set B : Finset V := univ.filter fun x => ∃ h : x ∉ W, ¬ (H.induce {v | v ∉ W}).Reachable u ⟨x, h⟩ with hB
    have hcov : (univ \ (A ∪ B)) ⊆ W := by
      intro x hx
      by_contra hxW
      rw [mem_sdiff, mem_union] at hx
      by_cases h : (H.induce {v | v ∉ W}).Reachable u ⟨x, hxW⟩
      · exact hx.2 (Or.inl (mem_filter.2 ⟨mem_univ _, hxW, h⟩))
      · exact hx.2 (Or.inr (mem_filter.2 ⟨mem_univ _, hxW, h⟩))
    have := hH.2 A B ⟨u, mem_filter.2 ⟨mem_univ _, u.2, SimpleGraph.Reachable.refl _⟩⟩
      ⟨v, mem_filter.2 ⟨mem_univ _, v.2, hr⟩⟩
      (by
        rw [disjoint_left]
        intro x hx hx'
        obtain ⟨_, h, h1⟩ := mem_filter.1 hx
        obtain ⟨_, h', h2⟩ := mem_filter.1 hx'
        exact h2 h1) (subset_univ _) (by
        intro a ha b hb hab
        obtain ⟨_, h, h1⟩ := mem_filter.1 ha
        obtain ⟨_, h', h2⟩ := mem_filter.1 hb
        refine h2 (h1.trans (SimpleGraph.Adj.reachable ?_))
        exact hab)
    have := card_le_card hcov
    omega
  · intro hH
    refine ⟨by simpa using hH.1, fun A B hA hB hd hs hn => ?_⟩
    have h := hH.cut (S := A) (T := B) (W := univ \ (A ∪ B)) hA hB hd
      (disjoint_sdiff.mono_left subset_union_left) (disjoint_sdiff.mono_left subset_union_right)
      (union_sdiff_of_subset (subset_univ _))
    rw [filter_false_of_mem (fun e he => hn _ (mem_product.1 he).1 _ (mem_product.1 he).2), card_empty, zero_add] at h
    exact h

theorem mem_members {R : SimpleGraph V} {U : Finset V} :
    U ∈ members c M R ↔ M ≤ U.card ∧ CC c R U ∧ ∀ U', CC c R U' → U ⊆ U' → U' = U := by
  classical
  unfold members
  rw [mem_filter]
  simp

theorem exists_member {R : SimpleGraph V} {U : Finset V} (hM : M ≤ U.card) (hU : CC c R U) :
    ∃ U' ∈ members c M R, U ⊆ U' := by
  classical
  obtain ⟨Z, hZ, hmax⟩ := exists_max_image (univ.filter fun Z => CC c R Z ∧ U ⊆ Z) card
    ⟨U, mem_filter.2 ⟨mem_univ _, hU, Subset.refl _⟩⟩
  rw [mem_filter] at hZ
  refine ⟨Z, mem_members.2 ⟨hM.trans (card_le_card hZ.2.2), hZ.2.1, fun W hg hZW => ?_⟩, hZ.2.2⟩
  exact (eq_of_subset_of_card_le hZW (hmax W (mem_filter.2 ⟨mem_univ _, hg, hZ.2.2.trans hZW⟩))).symm

theorem members_inter {R : SimpleGraph V} {U U' : Finset V} (hU : U ∈ members c M R) (hU' : U' ∈ members c M R) (h : U ≠ U') :
    (U ∩ U').card < c := by
  by_contra hlt
  push Not at hlt
  rw [mem_members] at hU hU'
  have hu := hU.2.1.union hU'.2.1 hlt
  exact h ((hU.2.2 _ hu subset_union_left).symm.trans (hU'.2.2 _ hu subset_union_right))

theorem bas_cover_sub {R R' : SimpleGraph V} (h : ∀ U ∈ members c M R, CC c R' U) {Y : Finset V}
    (hY : ∃ U ∈ members c M R, Y ⊆ U) : ∃ U ∈ members c M R', Y ⊆ U := by
  obtain ⟨U, hU, hYU⟩ := hY
  obtain ⟨U', hU', hs⟩ := exists_member (mem_members.1 hU).1 (h U hU)
  exact ⟨U', hU', hYU.trans hs⟩

/-- A `c`-connected set with at least `M` vertices, or an old member, stays covered when edges are added. -/
theorem cover_mono {R R' : SimpleGraph V} (h : ∀ U ∈ members c M R, CC c R' U) : cover c M R ≤ cover c M R' := by
  classical
  unfold cover
  refine card_le_card fun Y hY => ?_
  rw [mem_filter] at hY ⊢
  exact ⟨mem_univ _, bas_cover_sub h hY.2⟩

theorem members_eq_of_cover {R R' : SimpleGraph V} (h : ∀ U ∈ members c M R, CC c R' U) (he : cover c M R = cover c M R') :
    members c M R' = members c M R := by
  classical
  unfold cover at he
  have hE := eq_of_subset_of_card_le (fun Y hY => by
    rw [mem_filter] at hY ⊢
    exact ⟨mem_univ _, bas_cover_sub h hY.2⟩) he.ge
  have hiff : ∀ Y : Finset V, (∃ U ∈ members c M R, Y ⊆ U) ↔ ∃ U ∈ members c M R', Y ⊆ U := by
    intro Y
    have := Finset.ext_iff.1 hE Y
    simpa only [mem_filter, mem_univ, true_and] using this
  have key : ∀ Q Q' : SimpleGraph V,
      (∀ Y : Finset V, (∃ U ∈ members c M Q, Y ⊆ U) ↔ ∃ U ∈ members c M Q', Y ⊆ U) → members c M Q ⊆ members c M Q' := by
    intro Q Q' hq U hU
    obtain ⟨U', hU', h1⟩ := (hq U).1 ⟨U, hU, Subset.rfl⟩
    obtain ⟨U'', hU'', h2⟩ := (hq U').2 ⟨U', hU', Subset.rfl⟩
    have h3 : U'' = U := (mem_members.1 hU).2.2 U'' (mem_members.1 hU'').2.1 (h1.trans h2)
    subst h3
    rwa [Subset.antisymm h1 h2]
  exact Subset.antisymm (key _ _ fun Y => (hiff Y).symm) (key _ _ hiff)

/-- A new covered set makes the first component of the key larger. -/
theorem cover_lt {R R' : SimpleGraph V} (h : ∀ U ∈ members c M R, CC c R' U) {Y : Finset V} (hM : M ≤ Y.card) (hY : CC c R' Y)
    (hn : ¬ ∃ U ∈ members c M R, Y ⊆ U) : cover c M R < cover c M R' := by
  classical
  refine lt_of_le_of_ne (cover_mono h) fun he => hn ?_
  rw [← members_eq_of_cover h he]
  exact exists_member hM hY

/-- A set with at least `c + 1` vertices that is not `c`-connected has a small cut without edges. -/
theorem bas_not_cc {R : SimpleGraph V} {X : Finset V} (hX : c + 1 ≤ X.card) (hn : ¬ CC c R X) :
    ∃ A B W : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ Disjoint A W ∧ Disjoint B W ∧ A ∪ B ∪ W = X ∧
      (∀ a ∈ A, ∀ b ∈ B, ¬ R.Adj a b) ∧ W.card < c := by
  unfold CC at hn
  push Not at hn
  obtain ⟨A, B, hA, hB, hd, hs, hno, hc⟩ := hn hX
  exact ⟨A, B, X \ (A ∪ B), hA, hB, hd, disjoint_sdiff.mono_left subset_union_left,
    disjoint_sdiff.mono_left subset_union_right, union_sdiff_of_subset hs, hno, hc⟩

/-- A `c`-connected subset of `A ∪ B ∪ W` lies in `A ∪ W` or in `B ∪ W`. -/
theorem bas_side {R : SimpleGraph V} {A B W U : Finset V} (hU : CC c R U) (hd : Disjoint A B)
    (hn : ∀ a ∈ A, ∀ b ∈ B, ¬ R.Adj a b) (hc : W.card < c) (hs : U ⊆ A ∪ B ∪ W) : U ⊆ A ∪ W ∨ U ⊆ B ∪ W := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨b, hb, hb'⟩, ⟨a, ha, ha'⟩⟩ := And.intro (not_subset.1 hcon.1) (not_subset.1 hcon.2)
  have h1 := hs ha
  have h2 := hs hb
  simp only [mem_union] at h1 h2 ha' hb'
  refine bas_cut hU hd hn ((card_le_card (t := W) ?_).trans_lt hc)
    ⟨⟨a, mem_inter.2 ⟨by tauto, ha⟩⟩, ⟨b, mem_inter.2 ⟨by tauto, hb⟩⟩⟩
  intro x hx
  rw [mem_sdiff] at hx
  have := hs hx.1
  simp only [mem_union] at this hx
  tauto

theorem bas_card3 {A B W X : Finset V} (hAB : Disjoint A B) (hAW : Disjoint A W) (hBW : Disjoint B W) (hU : A ∪ B ∪ W = X) :
    X.card = A.card + B.card + W.card := by
  rw [← hU, card_union_of_disjoint (disjoint_union_left.2 ⟨hAW, hBW⟩), card_union_of_disjoint hAB]

theorem bas_adj_side {R : SimpleGraph V} {A B W X : Finset V} (hU : A ∪ B ∪ W = X) (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ R.Adj a b)
    {u v : V} (hu : u ∈ X) (hv : v ∈ X) (huv : R.Adj u v) :
    (u ∈ A ∪ W ∧ v ∈ A ∪ W) ∨ (u ∈ B ∪ W ∧ v ∈ B ∪ W) := by
  have m1 : u ∈ A → v ∈ B → False := fun h h' => hno u h v h' huv
  have m2 : v ∈ A → u ∈ B → False := fun h h' => hno v h u h' huv.symm
  subst hU
  simp only [mem_union] at hu hv ⊢
  tauto

/-- **Forest inequality** for the members. -/
theorem members_sum_card (hc : 1 ≤ c) {R : SimpleGraph V} {S : Finset (Finset V)} (hS : S ⊆ members c M R) (hne : S.Nonempty) :
    ∑ U ∈ S, U.card + (c - 1) ≤ (S.biUnion id).card + (c - 1) * S.card := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  subst hn
  rcases Nat.lt_or_ge 1 S.card with h1 | h1
  · set X := S.biUnion id with hX
    have hDU : ∀ D ∈ S, D ⊆ X := fun D hD => subset_biUnion_of_mem id hD
    obtain ⟨D1, hD1, D2, hD2, hne12⟩ := one_lt_card.1 h1
    have hU2 : c + 1 ≤ X.card := (mem_members.1 (hS hD1)).2.1.1.trans (card_le_card (hDU D1 hD1))
    have hng : ¬ CC c R X := fun hg => hne12
      (((mem_members.1 (hS hD1)).2.2 X hg (hDU D1 hD1)).symm.trans ((mem_members.1 (hS hD2)).2.2 X hg (hDU D2 hD2)))
    obtain ⟨A, B, W, ⟨a, ha⟩, ⟨b, hb⟩, hAB, hAW, hBW, hU, hno, hW⟩ := bas_not_cc hU2 hng
    have hside : ∀ D ∈ S, D ⊆ A ∪ W ∨ D ⊆ B ∪ W := fun D hD =>
      bas_side (mem_members.1 (hS hD)).2.1 hAB hno hW (hU ▸ hDU D hD)
    obtain ⟨Da, hDa, haD⟩ := mem_biUnion.1 (show a ∈ S.biUnion id by rw [← hX, ← hU]; simp [ha])
    obtain ⟨Db, hDb, hbD⟩ := mem_biUnion.1 (show b ∈ S.biUnion id by rw [← hX, ← hU]; simp [hb])
    simp only [id] at haD hbD
    set S1 := S.filter fun D => D ⊆ A ∪ W with hS1
    set S2 := S.filter fun D => ¬ D ⊆ A ∪ W with hS2
    have hne1 : S1.Nonempty := by
      refine ⟨Da, mem_filter.2 ⟨hDa, (hside Da hDa).resolve_right fun h => ?_⟩⟩
      rcases mem_union.1 (h haD) with h | h
      · exact disjoint_left.1 hAB ha h
      · exact disjoint_left.1 hAW ha h
    have hne2 : S2.Nonempty := by
      refine ⟨Db, mem_filter.2 ⟨hDb, fun h => ?_⟩⟩
      rcases mem_union.1 (h hbD) with h | h
      · exact disjoint_left.1 hAB h hb
      · exact disjoint_left.1 hBW hb h
    have hcard : S1.card + S2.card = S.card := card_filter_add_card_filter_not _
    have hsum : ∑ D ∈ S1, D.card + ∑ D ∈ S2, D.card = ∑ D ∈ S, D.card := sum_filter_add_sum_filter_not _ _ _
    have hp1 := hne1.card_pos
    have hp2 := hne2.card_pos
    have i1 : ∑ D ∈ S1, D.card + (c - 1) ≤ (S1.biUnion id).card + (c - 1) * S1.card :=
      ih S1.card (by omega) ((filter_subset _ _).trans hS) hne1 rfl
    have i2 : ∑ D ∈ S2, D.card + (c - 1) ≤ (S2.biUnion id).card + (c - 1) * S2.card :=
      ih S2.card (by omega) ((filter_subset _ _).trans hS) hne2 rfl
    have c1 : (S1.biUnion id).card ≤ (A ∪ W).card :=
      card_le_card (biUnion_subset.2 fun D hD => (mem_filter.1 hD).2)
    have c2 : (S2.biUnion id).card ≤ (B ∪ W).card :=
      card_le_card (biUnion_subset.2 fun D hD => (hside D (mem_filter.1 hD).1).resolve_left (mem_filter.1 hD).2)
    rw [card_union_of_disjoint hAW] at c1
    rw [card_union_of_disjoint hBW] at c2
    have c3 : X.card = A.card + B.card + W.card := by
      rw [← hU, card_union_of_disjoint (disjoint_union_left.2 ⟨hAW, hBW⟩), card_union_of_disjoint hAB]
    rw [← hcard, ← hsum, mul_add]
    omega
  · have : S.card = 1 := le_antisymm h1 hne.card_pos
    obtain ⟨D, rfl⟩ := card_eq_one.1 this
    simp

theorem q_le_card (hc : 1 ≤ c) (hM : 2 * c ≤ M) (R : SimpleGraph V) : q c M R ≤ Fintype.card V := by
  classical
  unfold q
  have hl : (loose (members c M R) univ).card + ((members c M R).biUnion id).card ≤ Fintype.card V := by
    rw [← card_univ, ← card_union_of_disjoint]
    · exact card_le_card (subset_univ _)
    · refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨U, hU, hxU⟩ := mem_biUnion.1 hx'
      exact (mem_filter.1 hx).2 U hU hxU
  rcases (members c M R).eq_empty_or_nonempty with h | h
  · rw [h] at hl ⊢
    rw [card_empty]
    omega
  · have h1 := members_sum_card hc (Subset.refl (members c M R)) h
    have h2 : (members c M R).card * M ≤ ∑ U ∈ members c M R, U.card := by
      rw [← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun U hU => (mem_members.1 hU).1
    have h3 : (c - 1) * (members c M R).card + (members c M R).card ≤ (members c M R).card * M := by
      have : c - 1 + 1 ≤ M := by omega
      calc _ = (members c M R).card * (c - 1 + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ this
    omega

theorem two_le_q (hV : 2 ≤ Fintype.card V) {R : SimpleGraph V} (h : univ ∉ members c M R) : 2 ≤ q c M R := by
  classical
  unfold q
  rcases Nat.lt_or_ge 1 (members c M R).card with h1 | h1
  · omega
  · rcases Nat.lt_or_ge 0 (members c M R).card with h0 | h0
    · obtain ⟨U, hU⟩ := card_eq_one.1 (show (members c M R).card = 1 by omega)
      have hne : U ≠ univ := by
        rintro rfl
        exact h (hU ▸ mem_singleton_self _)
      obtain ⟨x, hx⟩ : ∃ x, x ∉ U := by
        by_contra hcon
        push Not at hcon
        exact hne (eq_univ_of_forall hcon)
      have : 0 < (loose (members c M R) univ).card := card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, by
        rw [hU]; simpa using hx⟩⟩
      omega
    · have h2 : members c M R = ∅ := card_eq_zero.1 (by omega)
      have : loose (members c M R) (univ : Finset V) = univ := by
        rw [h2]; simp [loose]
      rw [this, card_univ]
      omega

open Classical in
/-- Ordered pairs of adjacent vertices of `X`. -/
noncomputable def bas_E (R : SimpleGraph V) (X : Finset V) : Finset (V × V) :=
  (X ×ˢ X).filter fun e => R.Adj e.1 e.2

theorem bas_mem_E {R : SimpleGraph V} {X : Finset V} {e : V × V} : e ∈ bas_E R X ↔ e.1 ∈ X ∧ e.2 ∈ X ∧ R.Adj e.1 e.2 := by
  classical
  unfold bas_E
  rw [mem_filter, mem_product, and_assoc]

theorem bas_E_le (R : SimpleGraph V) (X : Finset V) : (bas_E R X).card ≤ X.card * (X.card - 1) := by
  classical
  have : bas_E R X ⊆ X.offDiag := fun e he => by
    rw [bas_mem_E] at he
    exact mem_offDiag.2 ⟨he.1, he.2.1, he.2.2.ne⟩
  refine (card_le_card this).trans ?_
  rw [offDiag_card, Nat.mul_sub_one]

/-- (2.3), padded form. -/
theorem bas_edges (hc : 1 ≤ c) (hM : 2 * c ≤ M) {R : SimpleGraph V} {X : Finset V}
    (hX : ∀ Y ⊆ X, M ≤ Y.card → ¬ CC c R Y) {N : ℕ} (hN : X.card ≤ N) (hN' : M + 1 ≤ N) :
    (bas_E R X).card ≤ 2 * (M * (N + 1 - c)) := by
  classical
  induction hn : X.card using Nat.strong_induction_on generalizing X N with
  | _ n ih =>
  subst hn
  rcases Nat.lt_or_ge (M + 1) X.card with h1 | h1
  · suffices h : (bas_E R X).card ≤ 2 * (M * (X.card + 1 - c)) from
      h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
    by_cases hdeg : ∃ x ∈ X, (X.filter fun y => R.Adj x y).card ≤ M
    · obtain ⟨x, hx, hd⟩ := hdeg
      have e1 := card_erase_of_mem hx
      have i1 := ih (X.erase x).card (by omega) (X := X.erase x) (N := X.card - 1)
        (fun Y hY => hX Y (hY.trans (erase_subset _ _))) (by omega) (by omega) rfl
      have hsub : bas_E R X ⊆ bas_E R (X.erase x) ∪ ((X.filter fun y => R.Adj x y).image (fun y => (x, y)) ∪
          (X.filter fun y => R.Adj x y).image fun y => (y, x)) := by
        rintro ⟨u, v⟩ he
        rw [bas_mem_E] at he
        obtain ⟨hu, hv, huv⟩ := he
        simp only [mem_union, bas_mem_E, mem_image, mem_filter, mem_erase, Prod.mk.injEq] at hu hv huv ⊢
        by_cases h1 : u = x
        · subst h1
          exact Or.inr (Or.inl ⟨v, ⟨hv, huv⟩, rfl, rfl⟩)
        · by_cases h2 : v = x
          · subst h2
            exact Or.inr (Or.inr ⟨u, ⟨hu, huv.symm⟩, rfl, rfl⟩)
          · exact Or.inl ⟨⟨h1, hu⟩, ⟨h2, hv⟩, huv⟩
      have h2 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
      have h3 := card_image_le (s := X.filter fun y => R.Adj x y) (f := fun y => (x, y))
      have h4 := card_image_le (s := X.filter fun y => R.Adj x y) (f := fun y => (y, x))
      have h5 : X.card + 1 - c = (X.card - 1 + 1 - c) + 1 := by omega
      rw [h5, mul_add, mul_one]
      omega
    · push Not at hdeg
      obtain ⟨A, B, W, hA, hB, hAB, hAW, hBW, hU, hno, hW⟩ :=
        bas_not_cc (by omega) (hX X Subset.rfl (by omega))
      have hbig : ∀ A B : Finset V, A.Nonempty → A ∪ B ∪ W = X → (∀ a ∈ A, ∀ b ∈ B, ¬ R.Adj a b) →
          M + 1 ≤ (A ∪ W).card := by
        rintro A B ⟨a, ha⟩ hU hno
        refine (hdeg a (hU ▸ by simp [ha])).trans_le (card_le_card fun y hy => ?_)
        rw [mem_filter, ← hU] at hy
        have := hno a ha y
        simp only [mem_union] at hy ⊢
        tauto
      have g1 := hbig A B hA hU hno
      have g2 := hbig B A hB (by rw [union_comm B A]; exact hU) fun b hb a ha h => hno a ha b hb h.symm
      have c1 := card_union_of_disjoint hAW
      have c2 := card_union_of_disjoint hBW
      have c3 := bas_card3 hAB hAW hBW hU
      have p1 := hA.card_pos
      have p2 := hB.card_pos
      have s1 : A ∪ W ⊆ X := by rw [← hU]; intro x; simp only [mem_union]; tauto
      have s2 : B ∪ W ⊆ X := by rw [← hU]; intro x; simp only [mem_union]; tauto
      have i1 := ih (A ∪ W).card (by omega) (X := A ∪ W) (fun Y hY => hX Y (hY.trans s1)) le_rfl g1 rfl
      have i2 := ih (B ∪ W).card (by omega) (X := B ∪ W) (fun Y hY => hX Y (hY.trans s2)) le_rfl g2 rfl
      have hsub : bas_E R X ⊆ bas_E R (A ∪ W) ∪ bas_E R (B ∪ W) := by
        rintro ⟨u, v⟩ he
        rw [bas_mem_E] at he
        exact mem_union.2 ((bas_adj_side hU hno he.1 he.2.1 he.2.2).imp
          (fun h => bas_mem_E.2 ⟨h.1, h.2, he.2.2⟩) fun h => bas_mem_E.2 ⟨h.1, h.2, he.2.2⟩)
      have h2 := (card_le_card hsub).trans (card_union_le _ _)
      have h3 : M * ((A ∪ W).card + 1 - c) + M * ((B ∪ W).card + 1 - c) ≤ M * (X.card + 1 - c) := by
        rw [← mul_add]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
  · refine (bas_E_le R X).trans ?_
    calc X.card * (X.card - 1) ≤ (M + 1) * M := Nat.mul_le_mul h1 (by omega)
      _ ≤ (2 * (N + 1 - c)) * M := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

/-- Members inside `X`. -/
def bas_in (F : Finset (Finset V)) (X : Finset V) : Finset (Finset V) := F.filter fun U => U ⊆ X

theorem bas_mem_in {F : Finset (Finset V)} {X U : Finset V} : U ∈ bas_in F X ↔ U ∈ F ∧ U ⊆ X := mem_filter

/-- Ordered pairs of adjacent vertices of `X` that lie in no common set of `F`. -/
noncomputable def bas_O (R : SimpleGraph V) (F : Finset (Finset V)) (X : Finset V) : Finset (V × V) :=
  (bas_E R X).filter fun e => ∀ U ∈ F, ¬ (e.1 ∈ U ∧ e.2 ∈ U)

/-- The pairs that meet the part `A` of a small cut whose side `A ∪ W` contains no member. -/
theorem bas_pairs (hc : 1 ≤ c) (hM : 2 * c ≤ M) {R : SimpleGraph V} {A W : Finset V} (hAW : Disjoint A W) (hW : W.card < c)
    (hX : ∀ Y ⊆ A ∪ W, M ≤ Y.card → ¬ CC c R Y) :
    ((bas_E R (A ∪ W)).filter fun e => e.1 ∈ A ∨ e.2 ∈ A).card ≤ 2 * (M * A.card) := by
  classical
  have c1 := card_union_of_disjoint hAW
  rcases Nat.lt_or_ge M (A.card + (c - 1)) with h | h
  · refine (card_filter_le _ _).trans ((bas_edges hc hM hX (N := A.card + (c - 1)) (by omega) h).trans ?_)
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  · have hsub : ((bas_E R (A ∪ W)).filter fun e => e.1 ∈ A ∨ e.2 ∈ A) ⊆ A ×ˢ A ∪ (A ×ˢ W ∪ W ×ˢ A) := by
      rintro ⟨u, v⟩ he
      rw [mem_filter, bas_mem_E] at he
      simp only [mem_union, mem_product] at he ⊢
      tauto
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    refine (Nat.add_le_add_left (card_union_le _ _) _).trans ?_
    rw [card_product, card_product, card_product]
    calc _ = A.card * (A.card + 2 * W.card) := by ring
      _ ≤ A.card * (2 * M) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring

theorem bas_loose_add {R : SimpleGraph V} {F : Finset (Finset V)} {X A B W : Finset V} (hU : A ∪ B ∪ W = X)
    (hAB : Disjoint A B) (hAW : Disjoint A W) (hBW : Disjoint B W)
    (hside : ∀ U ∈ bas_in F X, U ⊆ A ∪ W ∨ U ⊆ B ∪ W) :
    (loose (bas_in F (A ∪ W)) (A ∪ W)).card + (loose (bas_in F (B ∪ W)) (B ∪ W)).card ≤ (loose (bas_in F X) X).card + W.card := by
  classical
  have d1 : ∀ x, x ∈ A → x ∉ B := fun x h => disjoint_left.1 hAB h
  rw [← card_union_add_card_inter, ← card_union_add_card_inter (loose (bas_in F X) X) W]
  have key : ∀ x U, U ∈ bas_in F X → x ∈ U → (U ∈ bas_in F (A ∪ W) ∧ x ∈ A ∪ W) ∨ (U ∈ bas_in F (B ∪ W) ∧ x ∈ B ∪ W) := by
    intro x U hUi hx
    exact (hside U hUi).imp (fun h => ⟨bas_mem_in.2 ⟨(bas_mem_in.1 hUi).1, h⟩, h hx⟩)
      (fun h => ⟨bas_mem_in.2 ⟨(bas_mem_in.1 hUi).1, h⟩, h hx⟩)
  refine Nat.add_le_add (card_le_card ?_) (card_le_card ?_)
  · intro x hx
    by_cases hxW : x ∈ W
    · exact mem_union_right _ hxW
    refine mem_union_left _ (mem_filter.2 ?_)
    rcases mem_union.1 hx with h | h
    · obtain ⟨h1, h2⟩ := mem_filter.1 h
      refine ⟨hU ▸ by simp only [mem_union] at h1 ⊢; tauto, fun U hUi hxU => ?_⟩
      rcases key x U hUi hxU with h3 | h3
      · exact h2 U h3.1 hxU
      · have := d1 x
        have := h3.2
        simp only [mem_union] at h1 this
        tauto
    · obtain ⟨h1, h2⟩ := mem_filter.1 h
      refine ⟨hU ▸ by simp only [mem_union] at h1 ⊢; tauto, fun U hUi hxU => ?_⟩
      rcases key x U hUi hxU with h3 | h3
      · have := d1 x
        have := h3.2
        simp only [mem_union] at h1 this
        tauto
      · exact h2 U h3.1 hxU
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_inter.1 hx
    obtain ⟨h1, h1'⟩ := mem_filter.1 h1
    obtain ⟨h2, h2'⟩ := mem_filter.1 h2
    refine mem_inter.2 ⟨mem_filter.2 ⟨hU ▸ by simp only [mem_union] at h1 ⊢; tauto, fun U hUi hxU => ?_⟩, ?_⟩
    · rcases key x U hUi hxU with h3 | h3
      · exact h1' U h3.1 hxU
      · exact h2' U h3.1 hxU
    · have := d1 x
      simp only [mem_union] at h1 h2
      tauto

/-- One side of a small cut contains no member. -/
theorem bas_step (hc : 1 ≤ c) (hM : 2 * c ≤ M) {R : SimpleGraph V} {F : Finset (Finset V)} {X A B W : Finset V}
    (hU : A ∪ B ∪ W = X) (hAB : Disjoint A B) (hAW : Disjoint A W) (hW : W.card < c)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ R.Adj a b) (hX : ∀ Y ⊆ A ∪ W, M ≤ Y.card → ¬ CC c R Y)
    (hin : bas_in F X = bas_in F (B ∪ W))
    (hT : (bas_O R (bas_in F (B ∪ W)) (B ∪ W)).card + 2 * (M * (c - 1)) ≤
      2 * (M * ((loose (bas_in F (B ∪ W)) (B ∪ W)).card + (c - 1) * (bas_in F (B ∪ W)).card))) :
    (bas_O R (bas_in F X) X).card + 2 * (M * (c - 1)) ≤
      2 * (M * ((loose (bas_in F X) X).card + (c - 1) * (bas_in F X).card)) := by
  classical
  have h1 : (loose (bas_in F (B ∪ W)) (B ∪ W)).card + A.card ≤ (loose (bas_in F X) X).card := by
    rw [← card_union_of_disjoint]
    · refine card_le_card fun x hx => mem_filter.2 ?_
      rcases mem_union.1 hx with h | h
      · obtain ⟨h1, h2⟩ := mem_filter.1 h
        exact ⟨hU ▸ by simp only [mem_union] at h1 ⊢; tauto, hin ▸ h2⟩
      · refine ⟨hU ▸ by simp [h], fun U hUi hxU => ?_⟩
        rw [hin] at hUi
        rcases mem_union.1 ((bas_mem_in.1 hUi).2 hxU) with h' | h'
        · exact disjoint_left.1 hAB h h'
        · exact disjoint_left.1 hAW h h'
    · refine disjoint_left.2 fun x hx h => ?_
      rcases mem_union.1 (mem_filter.1 hx).1 with h' | h'
      · exact disjoint_left.1 hAB h h'
      · exact disjoint_left.1 hAW h h'
  have h2 := bas_pairs hc hM hAW hW hX
  have hsub : bas_O R (bas_in F X) X ⊆ bas_O R (bas_in F (B ∪ W)) (B ∪ W) ∪
      (bas_E R (A ∪ W)).filter fun e => e.1 ∈ A ∨ e.2 ∈ A := by
    rintro ⟨u, v⟩ he
    unfold bas_O at he ⊢
    rw [mem_filter, bas_mem_E, hin] at he
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := he
    rw [mem_union, mem_filter, mem_filter, bas_mem_E, bas_mem_E]
    rcases bas_adj_side hU hno h1 h2 h3 with h | h
    · by_cases hA : u ∈ A ∨ v ∈ A
      · exact Or.inr ⟨⟨h.1, h.2, h3⟩, hA⟩
      · push Not at hA
        exact Or.inl ⟨⟨mem_union_right _ ((mem_union.1 h.1).resolve_left hA.1),
          mem_union_right _ ((mem_union.1 h.2).resolve_left hA.2), h3⟩, h4⟩
    · exact Or.inl ⟨⟨h.1, h.2, h3⟩, h4⟩
  have h3 := (card_le_card hsub).trans (card_union_le _ _)
  have h4 : M * ((loose (bas_in F (B ∪ W)) (B ∪ W)).card + (c - 1) * (bas_in F (B ∪ W)).card) + M * A.card ≤
      M * ((loose (bas_in F X) X).card + (c - 1) * (bas_in F X).card) := by
    rw [← mul_add, hin]
    exact Nat.mul_le_mul_left _ (by rw [hin] at h1; omega)
  omega

/-- (2.4). -/
theorem bas_outside (hc : 1 ≤ c) (hM : 2 * c ≤ M) (R : SimpleGraph V) {X : Finset V}
    (hI : ∀ U ∈ members c M R, U ⊆ X ∨ (U ∩ X).card < c) :
    (bas_O R (bas_in (members c M R) X) X).card ≤ 2 * (M * ((loose (bas_in (members c M R) X) X).card +
        (c - 1) * (bas_in (members c M R) X).card)) ∧
    ((bas_in (members c M R) X).Nonempty → (bas_O R (bas_in (members c M R) X) X).card + 2 * (M * (c - 1)) ≤
      2 * (M * ((loose (bas_in (members c M R) X) X).card + (c - 1) * (bas_in (members c M R) X).card))) := by
  classical
  -- a large `c`-connected subset lies in a member inside `X`
  have hbig : ∀ X : Finset V, (∀ U ∈ members c M R, U ⊆ X ∨ (U ∩ X).card < c) → ∀ Y ⊆ X, M ≤ Y.card → CC c R Y →
      ∃ U ∈ bas_in (members c M R) X, Y ⊆ U := by
    intro X hI Y hY hYM hYc
    obtain ⟨U, hU, hYU⟩ := exists_member hYM hYc
    refine ⟨U, bas_mem_in.2 ⟨hU, (hI U hU).resolve_right fun h => ?_⟩, hYU⟩
    have := card_le_card (subset_inter hYU hY)
    omega
  induction hn : X.card using Nat.strong_induction_on generalizing X with
  | _ n ih =>
  subst hn
  rcases (bas_in (members c M R) X).eq_empty_or_nonempty with he | hne
  · refine ⟨?_, fun h => absurd he h.ne_empty⟩
    have hl : loose (bas_in (members c M R) X) X = X := by
      rw [he]; simp [loose]
    rw [hl]
    refine (card_filter_le _ _).trans ?_
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
    rcases Nat.lt_or_ge M X.card with h | h
    · refine (bas_edges hc hM (N := X.card) (fun Y hY hYM hYc => ?_) le_rfl h).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
      obtain ⟨U, hU, -⟩ := hbig X hI Y hY hYM hYc
      rw [he] at hU
      exact notMem_empty _ hU
    · refine (bas_E_le R X).trans ?_
      calc X.card * (X.card - 1) ≤ X.card * (2 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
  · suffices h : (bas_O R (bas_in (members c M R) X) X).card + 2 * (M * (c - 1)) ≤
      2 * (M * ((loose (bas_in (members c M R) X) X).card + (c - 1) * (bas_in (members c M R) X).card)) from
      ⟨le_trans (Nat.le_add_right _ _) h, fun _ => h⟩
    obtain ⟨U0, hU0⟩ := hne
    have hU0' := bas_mem_in.1 hU0
    have hXM : M ≤ X.card := (mem_members.1 hU0'.1).1.trans (card_le_card hU0'.2)
    by_cases hcc : CC c R X
    · obtain ⟨U, hUi, hXU⟩ := hbig X hI X Subset.rfl hXM hcc
      have hO : bas_O R (bas_in (members c M R) X) X = ∅ := by
        refine filter_false_of_mem fun e he h => h U hUi ?_
        rw [bas_mem_E] at he
        exact ⟨hXU he.1, hXU he.2.1⟩
      rw [hO, card_empty, zero_add]
      refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
      have : 1 ≤ (bas_in (members c M R) X).card := card_pos.2 ⟨U0, hU0⟩
      have := Nat.mul_le_mul_left (c - 1) this
      omega
    · obtain ⟨A, B, W, hA, hB, hAB, hAW, hBW, hU, hno, hW⟩ := bas_not_cc (by omega) hcc
      have hno' : ∀ b ∈ B, ∀ a ∈ A, ¬ R.Adj b a := fun b hb a ha h => hno a ha b hb h.symm
      have hU' : B ∪ A ∪ W = X := by rw [union_comm B A]; exact hU
      have s1 : A ∪ W ⊆ X := by rw [← hU]; intro x; simp only [mem_union]; tauto
      have s2 : B ∪ W ⊆ X := by rw [← hU]; intro x; simp only [mem_union]; tauto
      have c1 := card_union_of_disjoint hAW
      have c2 := card_union_of_disjoint hBW
      have c3 := bas_card3 hAB hAW hBW hU
      have p1 := hA.card_pos
      have p2 := hB.card_pos
      have hside : ∀ U ∈ bas_in (members c M R) X, U ⊆ A ∪ W ∨ U ⊆ B ∪ W := fun U hUi =>
        bas_side (mem_members.1 (bas_mem_in.1 hUi).1).2.1 hAB hno hW (hU ▸ (bas_mem_in.1 hUi).2)
      have hABW : (A ∪ W) ∩ (B ∪ W) ⊆ W := by
        intro x hx
        have : x ∈ A → x ∉ B := fun h => disjoint_left.1 hAB h
        simp only [mem_inter, mem_union] at hx
        tauto
      have I1 : ∀ U ∈ members c M R, U ⊆ A ∪ W ∨ (U ∩ (A ∪ W)).card < c := by
        intro U hUm
        rcases hI U hUm with h | h
        · refine (hside U (bas_mem_in.2 ⟨hUm, h⟩)).imp id fun h' => ?_
          exact (card_le_card ((subset_inter inter_subset_right (inter_subset_left.trans h')).trans hABW)).trans_lt hW
        · exact Or.inr ((card_le_card (inter_subset_inter_left s1)).trans_lt h)
      have I2 : ∀ U ∈ members c M R, U ⊆ B ∪ W ∨ (U ∩ (B ∪ W)).card < c := by
        intro U hUm
        rcases hI U hUm with h | h
        · refine (hside U (bas_mem_in.2 ⟨hUm, h⟩)).symm.imp id fun h' => ?_
          exact (card_le_card ((subset_inter (inter_subset_left.trans h') inter_subset_right).trans hABW)).trans_lt hW
        · exact Or.inr ((card_le_card (inter_subset_inter_left s2)).trans_lt h)
      have i1 := (ih (A ∪ W).card (by omega) I1 rfl).2
      have i2 := (ih (B ∪ W).card (by omega) I2 rfl).2
      have hunion : bas_in (members c M R) X = bas_in (members c M R) (A ∪ W) ∪ bas_in (members c M R) (B ∪ W) := by
        ext U
        rw [mem_union, bas_mem_in, bas_mem_in, bas_mem_in]
        constructor
        · rintro ⟨h1, h2⟩
          exact (hside U (bas_mem_in.2 ⟨h1, h2⟩)).imp (fun h => ⟨h1, h⟩) (fun h => ⟨h1, h⟩)
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, h2.trans s1⟩
          · exact ⟨h1, h2.trans s2⟩
      rcases (bas_in (members c M R) (A ∪ W)).eq_empty_or_nonempty with e1 | e1
      · rcases (bas_in (members c M R) (B ∪ W)).eq_empty_or_nonempty with e2 | e2
        · rw [hunion, e1, e2] at hU0
          exact absurd hU0 (by simp)
        · refine bas_step hc hM hU hAB hAW hW hno (fun Y hY hYM hYc => ?_) (by rw [hunion, e1, empty_union]) (i2 e2)
          obtain ⟨U, hU, -⟩ := hbig _ I1 Y hY hYM hYc
          rw [e1] at hU
          exact notMem_empty _ hU
      · rcases (bas_in (members c M R) (B ∪ W)).eq_empty_or_nonempty with e2 | e2
        · refine bas_step hc hM hU' hAB.symm hBW hW hno' (fun Y hY hYM hYc => ?_) (by rw [hunion, e2, union_empty]) (i1 e1)
          obtain ⟨U, hU, -⟩ := hbig _ I2 Y hY hYM hYc
          rw [e2] at hU
          exact notMem_empty _ hU
        · have j1 := i1 e1
          have j2 := i2 e2
          have hl := bas_loose_add (R := R) hU hAB hAW hBW hside
          have hdis : Disjoint (bas_in (members c M R) (A ∪ W)) (bas_in (members c M R) (B ∪ W)) := by
            refine disjoint_left.2 fun U h1 h2 => ?_
            rw [bas_mem_in] at h1 h2
            have := card_le_card ((subset_inter h1.2 h2.2).trans hABW)
            have := (mem_members.1 h1.1).1
            omega
          have hcard : (bas_in (members c M R) X).card =
              (bas_in (members c M R) (A ∪ W)).card + (bas_in (members c M R) (B ∪ W)).card := by
            rw [hunion, card_union_of_disjoint hdis]
          have hsub : bas_O R (bas_in (members c M R) X) X ⊆
              bas_O R (bas_in (members c M R) (A ∪ W)) (A ∪ W) ∪ bas_O R (bas_in (members c M R) (B ∪ W)) (B ∪ W) := by
            rintro ⟨u, v⟩ he
            unfold bas_O at he ⊢
            rw [mem_filter, bas_mem_E] at he
            obtain ⟨⟨h1, h2, h3⟩, h4⟩ := he
            have n1 : ∀ U ∈ bas_in (members c M R) (A ∪ W), ¬ (u ∈ U ∧ v ∈ U) :=
              fun U hU => h4 U (hunion ▸ mem_union_left _ hU)
            have n2 : ∀ U ∈ bas_in (members c M R) (B ∪ W), ¬ (u ∈ U ∧ v ∈ U) :=
              fun U hU => h4 U (hunion ▸ mem_union_right _ hU)
            rw [mem_union, mem_filter, mem_filter, bas_mem_E, bas_mem_E]
            exact (bas_adj_side hU hno h1 h2 h3).imp (fun h => ⟨⟨h.1, h.2, h3⟩, n1⟩) fun h => ⟨⟨h.1, h.2, h3⟩, n2⟩
          have h3 := (card_le_card hsub).trans (card_union_le _ _)
          rw [hcard]
          have h4 : M * ((loose (bas_in (members c M R) (A ∪ W)) (A ∪ W)).card +
                (c - 1) * (bas_in (members c M R) (A ∪ W)).card) +
              M * ((loose (bas_in (members c M R) (B ∪ W)) (B ∪ W)).card +
                (c - 1) * (bas_in (members c M R) (B ∪ W)).card) ≤
              M * ((loose (bas_in (members c M R) X) X).card + (c - 1) *
                ((bas_in (members c M R) (A ∪ W)).card + (bas_in (members c M R) (B ∪ W)).card)) + M * (c - 1) := by
            rw [← mul_add, ← mul_add]
            refine Nat.mul_le_mul_left _ ?_
            rw [mul_add]
            omega
          omega

/-- Few edges lie outside the members (`outside` counts ordered pairs). -/
theorem outside_le (hc : 2 ≤ c) (hM : 2 * c ≤ M) (R : SimpleGraph V) : outside c M R ≤ 2 * ((c - 1) * M * q c M R) := by
  classical
  have h := (bas_outside (c := c) (M := M) (by omega) hM R (X := univ) fun U _ => Or.inl (subset_univ _)).1
  have hi : bas_in (members c M R) univ = members c M R := filter_true_of_mem fun U _ => subset_univ _
  rw [hi] at h
  have hO : outside c M R = (bas_O R (members c M R) univ).card := by
    unfold outside bas_O Eo
    congr 1
    ext e
    simp only [mem_filter, bas_mem_E, mem_univ, true_and, not_exists, not_and]
  rw [hO]
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  unfold q
  calc M * ((loose (members c M R) univ).card + (c - 1) * (members c M R).card)
      ≤ M * ((c - 1) * (loose (members c M R) univ).card + (c - 1) * (members c M R).card) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by omega)) _)
    _ = _ := by ring

end HighConn
