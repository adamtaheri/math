import Packing.Defs

/-! # Good sets, blocks, forest-like families -/

open Finset

namespace Packing

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem Good.mono {H H' : SimpleGraph V} (h : H ≤ H') {X : Finset V} (hX : Good H X) : Good H' X := by
  refine ⟨hX.1, fun A B hA hB hd hs hc => ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hX.2 A B hA hB hd hs hc
  exact ⟨a, ha, b, hb, h hab⟩

theorem good_pair {H : SimpleGraph V} {u v : V} (h : H.Adj u v) : Good H {u, v} := by
  refine ⟨by rw [card_pair h.ne], fun A B hA hB hd hs hc => ?_⟩
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hne : a ≠ b := fun e => disjoint_left.1 hd ha (e ▸ hb)
  have h1 := hs (mem_union_left _ ha)
  have h2 := hs (mem_union_right _ hb)
  simp only [mem_insert, mem_singleton] at h1 h2
  refine ⟨a, ha, b, hb, ?_⟩
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd rfl hne
  · exact h
  · exact h.symm
  · exact absurd rfl hne

/-- Use the cut `(A, B)` of a bigger set on a good set `X` that meets both parts. -/
theorem good_cut {H : SimpleGraph V} {X A B : Finset V} (hX : Good H X) (hA : (A ∩ X).Nonempty)
    (hB : (B ∩ X).Nonempty) (hd : Disjoint A B) (hc : (X \ (A ∪ B)).card ≤ 1) :
    ∃ a ∈ A, a ∈ X ∧ ∃ b ∈ B, b ∈ X ∧ H.Adj a b := by
  obtain ⟨a, ha, b, hb, hab⟩ := hX.2 (A ∩ X) (B ∩ X) hA hB
    (hd.mono inter_subset_left inter_subset_left)
    (union_subset inter_subset_right inter_subset_right) (by
      refine le_trans (card_le_card ?_) hc
      intro x hx
      simp only [mem_sdiff, mem_union, mem_inter] at hx ⊢
      tauto)
  rw [mem_inter] at ha hb
  exact ⟨a, ha.1, ha.2, b, hb.1, hb.2, hab⟩

theorem good_exists_not_mem {S C : Finset V} (h2 : 2 ≤ S.card) (hc : C.card ≤ 1) : ∃ x ∈ S, x ∉ C := by
  by_contra h
  push Not at h
  have := card_le_card (show S ⊆ C from h)
  omega

/-- Two good sets sharing at least two vertices have a good union. -/
theorem Good.union {H : SimpleGraph V} {X Y : Finset V} (hX : Good H X) (hY : Good H Y)
    (h : 2 ≤ (X ∩ Y).card) : Good H (X ∪ Y) := by
  refine ⟨h.trans (card_le_card (inter_subset_left.trans subset_union_left)), fun A B hA hB hd hs hc => ?_⟩
  have key : ∀ W, W ⊆ X ∪ Y → Good H W → (A ∩ W).Nonempty → (B ∩ W).Nonempty →
      ∃ a ∈ A, ∃ b ∈ B, H.Adj a b := by
    intro W hW hg h1 h2
    obtain ⟨a, ha, -, b, hb, -, hab⟩ := good_cut hg h1 h2 hd
      ((card_le_card (sdiff_subset_sdiff hW (Subset.refl _))).trans hc)
    exact ⟨a, ha, b, hb, hab⟩
  obtain ⟨w, hw, hwC⟩ := good_exists_not_mem h hc
  rw [mem_inter] at hw
  have hwAB : w ∈ A ∪ B := by
    by_contra hn
    exact hwC (mem_sdiff.2 ⟨mem_union_left _ hw.1, hn⟩)
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  rcases mem_union.1 hwAB with hwA | hwB
  · rcases mem_union.1 (hs (mem_union_right _ hb)) with hbX | hbY
    · exact key X subset_union_left hX ⟨w, mem_inter.2 ⟨hwA, hw.1⟩⟩ ⟨b, mem_inter.2 ⟨hb, hbX⟩⟩
    · exact key Y subset_union_right hY ⟨w, mem_inter.2 ⟨hwA, hw.2⟩⟩ ⟨b, mem_inter.2 ⟨hb, hbY⟩⟩
  · rcases mem_union.1 (hs (mem_union_left _ ha)) with haX | haY
    · exact key X subset_union_left hX ⟨a, mem_inter.2 ⟨ha, haX⟩⟩ ⟨w, mem_inter.2 ⟨hwB, hw.1⟩⟩
    · exact key Y subset_union_right hY ⟨a, mem_inter.2 ⟨ha, haY⟩⟩ ⟨w, mem_inter.2 ⟨hwB, hw.2⟩⟩

/-- A good set with at least three vertices has minimum degree at least two. -/
theorem Good.two_le_degIn {H : SimpleGraph V} {X : Finset V} (hX : Good H X) (h3 : 3 ≤ X.card) {x : V}
    (hx : x ∈ X) : 2 ≤ degIn H X x := by
  classical
  by_contra hlt
  set N := X.filter fun y => H.Adj x y with hN
  have hNc : N.card ≤ 1 := by
    have : degIn H X x = N.card := by unfold degIn; congr
    omega
  have hxN : x ∉ N := by simp [hN]
  have hcard : 3 ≤ (X \ N).card + N.card := by
    have := card_sdiff_add_card_eq_card (show N ⊆ X from filter_subset _ _)
    omega
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ X \ N, y ∉ ({x} : Finset V) :=
    good_exists_not_mem (by omega) (by simp)
  obtain ⟨a, ha, b, hb, hab⟩ := hX.2 {x} ((X \ N) \ {x}) ⟨x, mem_singleton_self x⟩
    ⟨y, mem_sdiff.2 ⟨hy, hyx⟩⟩ disjoint_sdiff
    (union_subset (singleton_subset_iff.2 hx) (sdiff_subset.trans sdiff_subset)) (by
      refine le_trans (card_le_card ?_) hNc
      intro z hz
      simp only [mem_sdiff, mem_union, mem_singleton] at hz
      by_contra hzN
      tauto)
  rw [mem_singleton] at ha
  subst ha
  simp only [mem_sdiff] at hb
  exact hb.1.2 (mem_filter.2 ⟨hb.1.1, hab⟩)

theorem mem_blocks {H : SimpleGraph V} {X Y : Finset V} :
    Y ∈ blocks H X ↔ Y ⊆ X ∧ Good H Y ∧ ∀ Z, Z ⊆ X → Good H Z → Y ⊆ Z → Z = Y := by
  classical
  unfold blocks
  rw [mem_filter, mem_powerset]

theorem exists_block {H : SimpleGraph V} {X Y : Finset V} (hYX : Y ⊆ X) (hY : Good H Y) :
    ∃ Z ∈ blocks H X, Y ⊆ Z := by
  classical
  obtain ⟨Z, hZ, hmax⟩ := exists_max_image (X.powerset.filter fun Z => Good H Z ∧ Y ⊆ Z) card
    ⟨Y, mem_filter.2 ⟨mem_powerset.2 hYX, hY, Subset.refl _⟩⟩
  rw [mem_filter, mem_powerset] at hZ
  refine ⟨Z, mem_blocks.2 ⟨hZ.1, hZ.2.1, fun W hW hg hZW => ?_⟩, hZ.2.2⟩
  exact (eq_of_subset_of_card_le hZW
    (hmax W (mem_filter.2 ⟨mem_powerset.2 hW, hg, hZ.2.2.trans hZW⟩))).symm

theorem blocks_eq_singleton {H : SimpleGraph V} {X : Finset V} (hX : Good H X) : blocks H X = {X} := by
  ext Y
  rw [mem_blocks, mem_singleton]
  constructor
  · rintro ⟨h1, -, h3⟩
    exact (h3 X (Subset.refl _) hX h1).symm
  · rintro rfl
    exact ⟨Subset.refl _, hX, fun Z hZ _ hYZ => Subset.antisymm hZ hYZ⟩

theorem blocks_forest (H : SimpleGraph V) (X : Finset V) : Forest (blocks H X) := by
  classical
  refine ⟨fun D hD => (mem_blocks.1 hD).2.1.1, ?_⟩
  suffices h : ∀ n, ∀ S ⊆ blocks H X, S.card = n → S.Nonempty →
      ∑ D ∈ S, D.card + 1 ≤ (S.biUnion id).card + S.card from fun S hS hne => h _ S hS rfl hne
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS hn hne
  rcases Nat.lt_or_ge 1 S.card with h1 | h1
  · set U := S.biUnion id with hU
    have hDU : ∀ D ∈ S, D ⊆ U := fun D hD => subset_biUnion_of_mem id hD
    have hUX : U ⊆ X := biUnion_subset.2 fun D hD => (mem_blocks.1 (hS hD)).1
    obtain ⟨D1, hD1, D2, hD2, hne12⟩ := one_lt_card.1 h1
    have hU2 : 2 ≤ U.card := (mem_blocks.1 (hS hD1)).2.1.1.trans (card_le_card (hDU D1 hD1))
    have hng : ¬ Good H U := fun hg => hne12
      (((mem_blocks.1 (hS hD1)).2.2 U hUX hg (hDU D1 hD1)).symm.trans
        ((mem_blocks.1 (hS hD2)).2.2 U hUX hg (hDU D2 hD2)))
    unfold Good at hng
    push Not at hng
    obtain ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, hd, hs, hc, hno⟩ := hng hU2
    have hsplit : ∀ D ∈ S, (A ∩ D).Nonempty → (B ∩ D).Nonempty → False := by
      intro D hD h1 h2
      obtain ⟨a, ha, -, b, hb, -, hab⟩ := good_cut (mem_blocks.1 (hS hD)).2.1 h1 h2 hd
        ((card_le_card (sdiff_subset_sdiff (hDU D hD) (Subset.refl _))).trans hc)
      exact hno a ha b hb hab
    obtain ⟨Da, hDa, haD⟩ := mem_biUnion.1 (hs (mem_union_left B ha))
    obtain ⟨Db, hDb, hbD⟩ := mem_biUnion.1 (hs (mem_union_right A hb))
    set S1 := S.filter fun D => (B ∩ D).Nonempty with hS1
    set S2 := S.filter fun D => ¬ (B ∩ D).Nonempty with hS2
    have hne1 : S1.Nonempty := ⟨Db, mem_filter.2 ⟨hDb, b, mem_inter.2 ⟨hb, hbD⟩⟩⟩
    have hne2 : S2.Nonempty :=
      ⟨Da, mem_filter.2 ⟨hDa, fun h => hsplit Da hDa ⟨a, mem_inter.2 ⟨ha, haD⟩⟩ h⟩⟩
    have hcard : S1.card + S2.card = S.card := card_filter_add_card_filter_not _
    have hsum : ∑ D ∈ S1, D.card + ∑ D ∈ S2, D.card = ∑ D ∈ S, D.card :=
      sum_filter_add_sum_filter_not _ _ _
    have hp1 := hne1.card_pos
    have hp2 := hne2.card_pos
    have i1 := ih S1.card (by omega) S1 ((filter_subset _ _).trans hS) rfl hne1
    have i2 := ih S2.card (by omega) S2 ((filter_subset _ _).trans hS) rfl hne2
    have u1 : S1.biUnion id ⊆ U \ A := by
      intro x hx
      obtain ⟨D, hD, hxD⟩ := mem_biUnion.1 hx
      rw [mem_filter] at hD
      exact mem_sdiff.2 ⟨hDU D hD.1 hxD, fun hxA => hsplit D hD.1 ⟨x, mem_inter.2 ⟨hxA, hxD⟩⟩ hD.2⟩
    have u2 : S2.biUnion id ⊆ U \ B := by
      intro x hx
      obtain ⟨D, hD, hxD⟩ := mem_biUnion.1 hx
      rw [mem_filter] at hD
      exact mem_sdiff.2 ⟨hDU D hD.1 hxD, fun hxB => hD.2 ⟨x, mem_inter.2 ⟨hxB, hxD⟩⟩⟩
    have c1 := card_le_card u1
    have c2 := card_le_card u2
    have e1 := card_sdiff_add_card_eq_card (subset_union_left.trans hs)
    have e2 := card_sdiff_add_card_eq_card (subset_union_right.trans hs)
    have e3 := card_sdiff_add_card_eq_card hs
    have e4 := card_union_of_disjoint hd
    omega
  · have : S.card = 1 := le_antisymm h1 hne.card_pos
    obtain ⟨D, rfl⟩ := card_eq_one.1 this
    simp

/-- Two members of a forest-like family sharing two vertices are equal. -/
theorem Forest.eq_of_inter {F : Finset (Finset V)} (hF : Forest F) {A B : Finset V} (hA : A ∈ F) (hB : B ∈ F)
    (h : 2 ≤ (A ∩ B).card) : A = B := by
  by_contra hne
  have := hF.2 {A, B} (by intro x; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> assumption)
    ⟨A, by simp⟩
  rw [sum_pair hne, card_pair hne, biUnion_insert, singleton_biUnion] at this
  have h2 := card_union_add_card_inter A B
  simp only [id] at this
  omega

theorem Forest.eq_of_mem {F : Finset (Finset V)} (hF : Forest F) {A B : Finset V} (hA : A ∈ F) (hB : B ∈ F)
    {u v : V} (huv : u ≠ v) (h1 : u ∈ A) (h2 : v ∈ A) (h3 : u ∈ B) (h4 : v ∈ B) : A = B := by
  refine hF.eq_of_inter hA hB ?_
  rw [← card_pair huv]
  refine card_le_card ?_
  intro x
  simp only [mem_insert, mem_singleton, mem_inter]
  rintro (rfl | rfl) <;> exact ⟨by assumption, by assumption⟩

theorem Forest.subset {F F' : Finset (Finset V)} (hF : Forest F) (h : F' ⊆ F) : Forest F' := by
  exact ⟨fun D hD => hF.1 D (h hD), fun S hS => hF.2 S (hS.trans h)⟩

/-- The forest inequality survives shrinking the members. -/
theorem good_shrink {F : Finset (Finset V)} (hF : Forest F) {S : Finset (Finset V)} (hS : S ⊆ F)
    (hne : S.Nonempty) (f : Finset V → Finset V) (hf : ∀ D ∈ S, f D ⊆ D) :
    ∑ D ∈ S, (f D).card + 1 ≤ (S.biUnion f).card + S.card := by
  have h1 := hF.2 S hS hne
  have h2 : (S.biUnion id).card ≤ (S.biUnion f).card + ∑ D ∈ S, (D \ f D).card := by
    refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_biUnion.1 hx
    by_cases hxf : x ∈ f D
    · exact mem_union_left _ (mem_biUnion.2 ⟨D, hD, hxf⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨D, hD, mem_sdiff.2 ⟨hxD, hxf⟩⟩)
  have h3 : ∑ D ∈ S, D.card = ∑ D ∈ S, (D \ f D).card + ∑ D ∈ S, (f D).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun D hD => (card_sdiff_add_card_eq_card (hf D hD)).symm
  omega

/-- Refining every member of a forest-like family by a forest-like family inside it gives a forest-like family. -/
theorem Forest.biUnion {F : Finset (Finset V)} (hF : Forest F) (g : Finset V → Finset (Finset V))
    (hg : ∀ X ∈ F, Forest (g X)) (hs : ∀ X ∈ F, ∀ D ∈ g X, D ⊆ X) : Forest (F.biUnion g) := by
  classical
  refine ⟨fun D hD => ?_, fun S hS hne => ?_⟩
  · obtain ⟨X, hX, hD⟩ := mem_biUnion.1 hD
    exact (hg X hX).1 D hD
  set P := F.filter fun X => (S ∩ g X).Nonempty with hP
  have hPF : P ⊆ F := filter_subset _ _
  have hSP : S = P.biUnion fun X => S ∩ g X := by
    ext D
    rw [mem_biUnion]
    constructor
    · intro hD
      obtain ⟨X, hX, hDX⟩ := mem_biUnion.1 (hS hD)
      have := mem_inter.2 ⟨hD, hDX⟩
      exact ⟨X, mem_filter.2 ⟨hX, D, this⟩, this⟩
    · rintro ⟨X, -, h⟩
      exact (mem_inter.1 h).1
  have hdis : (P : Set (Finset V)).PairwiseDisjoint fun X => S ∩ g X := by
    intro X hX Y hY hXY
    refine disjoint_left.2 fun D h1 h2 => hXY ?_
    have hX' := hPF hX
    have hY' := hPF hY
    have d1 := (mem_inter.1 h1).2
    have d2 := (mem_inter.1 h2).2
    exact hF.eq_of_inter hX' hY' (((hg X hX').1 D d1).trans
      (card_le_card (subset_inter (hs X hX' D d1) (hs Y hY' D d2))))
  have hPne : P.Nonempty := by
    obtain ⟨D, hD⟩ := hne
    rw [hSP] at hD
    obtain ⟨X, hX, -⟩ := mem_biUnion.1 hD
    exact ⟨X, hX⟩
  have h1 := good_shrink hF hPF hPne (fun X => (S ∩ g X).biUnion id) fun X hX =>
    biUnion_subset.2 fun D hD => hs X (hPF hX) D (mem_inter.1 hD).2
  have h2 : (P.biUnion fun X => (S ∩ g X).biUnion id).card ≤ (S.biUnion id).card := by
    refine card_le_card (biUnion_subset.2 fun X _ => biUnion_subset_biUnion_of_subset_left _ inter_subset_left)
  have h3 : ∑ X ∈ P, (∑ D ∈ S ∩ g X, D.card + 1) ≤
      ∑ X ∈ P, (((S ∩ g X).biUnion id).card + (S ∩ g X).card) :=
    sum_le_sum fun X hX => (hg X (hPF hX)).2 _ inter_subset_right (mem_filter.1 hX).2
  rw [sum_add_distrib, sum_add_distrib, ← sum_biUnion hdis, ← card_biUnion hdis, ← hSP, sum_const,
    smul_eq_mul, mul_one] at h3
  omega

/-- If every edge of `Q` lies inside a member of the forest-like family `F`, then so does every good set of `Q`. -/
theorem Forest.good_subset {F : Finset (Finset V)} (hF : Forest F) {Q : SimpleGraph V}
    (hQ : ∀ u v, Q.Adj u v → ∃ D ∈ F, u ∈ D ∧ v ∈ D) {Z : Finset V} (hZ : Good Q Z) : ∃ D ∈ F, Z ⊆ D := by
  classical
  by_contra hcon
  push Not at hcon
  set S := F.filter fun D => 2 ≤ (D ∩ Z).card with hSdef
  have hSF : S ⊆ F := filter_subset _ _
  have hmemS : ∀ u v, u ∈ Z → v ∈ Z → u ≠ v → ∀ D ∈ F, u ∈ D → v ∈ D → D ∈ S := by
    intro u v hu hv huv D hD huD hvD
    refine mem_filter.2 ⟨hD, one_lt_card.2 ⟨u, mem_inter.2 ⟨huD, hu⟩, v, mem_inter.2 ⟨hvD, hv⟩, huv⟩⟩
  have hSne : S.Nonempty := by
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 hZ.1
    obtain ⟨a, ha, b, hb, hab⟩ := hZ.2 {u} (Z \ {u}) ⟨u, mem_singleton_self u⟩
      ⟨v, mem_sdiff.2 ⟨hv, by rw [mem_singleton]; exact huv.symm⟩⟩ disjoint_sdiff
      (union_subset (singleton_subset_iff.2 hu) sdiff_subset) (by
        rw [union_sdiff_of_subset (singleton_subset_iff.2 hu)]; simp)
    rw [mem_singleton] at ha
    subst ha
    obtain ⟨D, hD, h1, h2⟩ := hQ a b hab
    exact ⟨D, hmemS a b hu (mem_sdiff.1 hb).1 hab.ne D hD h1 h2⟩
  set W := Z.filter fun x => 2 ≤ (S.filter fun D => x ∈ D).card with hW
  have hWZ : W ⊆ Z := filter_subset _ _
  obtain ⟨D, hD, hDW⟩ : ∃ D ∈ S, (W ∩ D).card ≤ 1 := by
    by_contra hall
    push Not at hall
    have a1 := good_shrink hF hSF hSne (fun D => D ∩ Z) fun D _ => inter_subset_left
    have a2 : W.card * 2 ≤ ∑ D ∈ S, (W ∩ D).card := le_sum_card_inter fun x hx => (mem_filter.1 hx).2
    have a3 : S.card * 2 ≤ ∑ D ∈ S, (W ∩ D).card := by
      rw [← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun D hD => hall D hD
    have a4 : (S.biUnion fun D => D ∩ Z).card ≤ W.card + ∑ D ∈ S, ((D ∩ Z) \ W).card := by
      refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
      intro x hx
      obtain ⟨D, hD, hxD⟩ := mem_biUnion.1 hx
      by_cases hxf : x ∈ W
      · exact mem_union_left _ hxf
      · exact mem_union_right _ (mem_biUnion.2 ⟨D, hD, mem_sdiff.2 ⟨hxD, hxf⟩⟩)
    have a5 : ∑ D ∈ S, (D ∩ Z).card = ∑ D ∈ S, ((D ∩ Z) \ W).card + ∑ D ∈ S, (W ∩ D).card := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun D _ => ?_
      rw [← card_sdiff_add_card_inter (D ∩ Z) W]
      congr 2
      ext x
      simp only [mem_inter]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h3, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h2, hWZ h1⟩, h1⟩
    omega
  have hDF := hSF hD
  obtain ⟨a, ha, haW⟩ := good_exists_not_mem (mem_filter.1 hD).2 hDW
  obtain ⟨b, hbZ, hbD⟩ := not_subset.1 (hcon D hDF)
  rw [mem_inter] at ha
  obtain ⟨x, hx, y, hy, hxy⟩ := hZ.2 ((D ∩ Z) \ W) (Z \ D)
    ⟨a, mem_sdiff.2 ⟨mem_inter.2 ha, fun h => haW (mem_inter.2 ⟨h, ha.1⟩)⟩⟩ ⟨b, mem_sdiff.2 ⟨hbZ, hbD⟩⟩
    (disjoint_left.2 fun x h1 h2 => (mem_sdiff.1 h2).2 (mem_inter.1 (mem_sdiff.1 h1).1).1)
    (union_subset (sdiff_subset.trans inter_subset_right) sdiff_subset) (by
      refine le_trans (card_le_card ?_) hDW
      intro z hz
      simp only [mem_sdiff, mem_union, mem_inter] at hz ⊢
      tauto)
  rw [mem_sdiff, mem_inter] at hx
  rw [mem_sdiff] at hy
  obtain ⟨D', hD', h1, h2⟩ := hQ x y hxy
  have hD'S := hmemS x y hx.1.2 hy.1 hxy.ne D' hD' h1 h2
  refine hx.2 (mem_filter.2 ⟨hx.1.2, one_lt_card.2 ⟨D, mem_filter.2 ⟨hD, hx.1.1⟩, D',
    mem_filter.2 ⟨hD'S, h1⟩, ?_⟩⟩)
  rintro rfl
  exact hy.2 h2

/-- If moreover every member of `F` is good for `Q`, the blocks of `Q` on a set `A` that is a member of a
forest-like family refined by `F` are the members of `F` inside `A`. -/
theorem blocks_eq_inside {F : Finset (Finset V)} (hF : Forest F) {Q : SimpleGraph V}
    (hQ : ∀ u v, Q.Adj u v → ∃ D ∈ F, u ∈ D ∧ v ∈ D) (hgood : ∀ D ∈ F, Good Q D) {A : Finset V}
    (hA : ∀ D ∈ F, 2 ≤ (D ∩ A).card → D ⊆ A) : blocks Q A = inside F A := by
  ext Y
  rw [mem_blocks]
  unfold inside
  rw [mem_filter]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨D, hD, hYD⟩ := hF.good_subset hQ h2
    have hDA := hA D hD (h2.1.trans (card_le_card (subset_inter hYD h1)))
    have := h3 D hDA (hgood D hD) hYD
    subst this
    exact ⟨hD, h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h2, hgood Y h1, fun Z _ hZ hYZ => ?_⟩
    obtain ⟨D, hD, hZD⟩ := hF.good_subset hQ hZ
    have := hF.eq_of_inter h1 hD ((hF.1 Y h1).trans (card_le_card (subset_inter (Subset.refl _) (hYZ.trans hZD))))
    subst this
    exact Subset.antisymm hZD hYZ

theorem inside_blocks (H : SimpleGraph V) (X : Finset V) : inside (blocks H X) X = blocks H X := by
  unfold inside
  exact filter_true_of_mem fun D hD => (mem_blocks.1 hD).1

/-- The potential (trees plus pieces) of a nonempty set is at least two. -/
theorem two_le_pot {F : Finset (Finset V)} (hF : Forest F) {A : Finset V} (hA : A.Nonempty) : 2 ≤ pot F A := by
  unfold pot pieces
  rw [← Nat.cast_sum]
  rcases (inside F A).eq_empty_or_nonempty with h | h
  · have : iso F A = A := by
      unfold iso
      rw [h]
      exact filter_true_of_mem fun x _ D hD => absurd hD (notMem_empty D)
    rw [this, h]
    have := hA.card_pos
    simp only [sum_empty, card_empty]
    omega
  · have h1 := hF.2 (inside F A) (filter_subset _ _) h
    have h2 : ((inside F A).biUnion id).card ≤ A.card :=
      card_le_card (biUnion_subset.2 fun D hD => (mem_filter.1 hD).2)
    have := h.card_pos
    omega

/-- Deleting an edge whose (distinct) ends stay in a common good set does not destroy goodness (up to adding that set). -/
theorem good_union_of_deleteEdge {H : SimpleGraph V} {u v : V} {Y Z : Finset V} (huv : u ≠ v)
    (hZ : Good (H.deleteEdges {s(u, v)}) Z) (huZ : u ∈ Z) (hvZ : v ∈ Z) (hY : Good H Y) (huY : u ∈ Y) (hvY : v ∈ Y) :
    Good (H.deleteEdges {s(u, v)}) (Y ∪ Z) := by
  refine ⟨hY.1.trans (card_le_card subset_union_left), fun A B hA hB hd hs hc => ?_⟩
  have kZ : (A ∩ Z).Nonempty → (B ∩ Z).Nonempty → ∃ a ∈ A, ∃ b ∈ B, (H.deleteEdges {s(u, v)}).Adj a b := by
    intro h1 h2
    obtain ⟨a, ha, -, b, hb, -, hab⟩ := good_cut hZ h1 h2 hd
      ((card_le_card (sdiff_subset_sdiff subset_union_right (Subset.refl _))).trans hc)
    exact ⟨a, ha, b, hb, hab⟩
  have kY : (A ∩ Y).Nonempty → (B ∩ Y).Nonempty → ∃ a ∈ A, ∃ b ∈ B, (H.deleteEdges {s(u, v)}).Adj a b := by
    intro h1 h2
    obtain ⟨a, ha, -, b, hb, -, hab⟩ := good_cut hY h1 h2 hd
      ((card_le_card (sdiff_subset_sdiff subset_union_left (Subset.refl _))).trans hc)
    by_cases he : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact kZ ⟨a, mem_inter.2 ⟨ha, huZ⟩⟩ ⟨b, mem_inter.2 ⟨hb, hvZ⟩⟩
      · exact kZ ⟨a, mem_inter.2 ⟨ha, hvZ⟩⟩ ⟨b, mem_inter.2 ⟨hb, huZ⟩⟩
    · exact ⟨a, ha, b, hb, SimpleGraph.deleteEdges_adj.2 ⟨hab, he⟩⟩
  obtain ⟨w, hw, hwC⟩ := good_exists_not_mem (S := {u, v}) (card_pair huv).ge hc
  have hwY : w ∈ Y := by
    rw [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hwZ : w ∈ Z := by
    rw [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hwAB : w ∈ A ∪ B := by
    by_contra hn
    exact hwC (mem_sdiff.2 ⟨mem_union_left _ hwY, hn⟩)
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  rcases mem_union.1 hwAB with hwA | hwB
  · rcases mem_union.1 (hs (mem_union_right _ hb)) with hbY | hbZ
    · exact kY ⟨w, mem_inter.2 ⟨hwA, hwY⟩⟩ ⟨b, mem_inter.2 ⟨hb, hbY⟩⟩
    · exact kZ ⟨w, mem_inter.2 ⟨hwA, hwZ⟩⟩ ⟨b, mem_inter.2 ⟨hb, hbZ⟩⟩
  · rcases mem_union.1 (hs (mem_union_left _ ha)) with haY | haZ
    · exact kY ⟨a, mem_inter.2 ⟨ha, haY⟩⟩ ⟨w, mem_inter.2 ⟨hwB, hwY⟩⟩
    · exact kZ ⟨a, mem_inter.2 ⟨ha, haZ⟩⟩ ⟨w, mem_inter.2 ⟨hwB, hwZ⟩⟩

/-- Deleting an edge that does not lie inside `Y` keeps `Y` good. -/
theorem good_deleteEdge_of_not_mem {H : SimpleGraph V} {u v : V} {Y : Finset V} (hY : Good H Y)
    (h : ¬ (u ∈ Y ∧ v ∈ Y)) : Good (H.deleteEdges {s(u, v)}) Y := by
  refine ⟨hY.1, fun A B hA hB hd hs hc => ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hY.2 A B hA hB hd hs hc
  have haY := hs (mem_union_left _ ha)
  have hbY := hs (mem_union_right _ hb)
  refine ⟨a, ha, b, hb, SimpleGraph.deleteEdges_adj.2 ⟨hab, fun he => h ?_⟩⟩
  rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨haY, hbY⟩
  · exact ⟨hbY, haY⟩

theorem blocks_deleteEdge {H : SimpleGraph V} {u v : V} {X Z : Finset V}
    (hZ : Good (H.deleteEdges {s(u, v)}) Z) (huZ : u ∈ Z) (hvZ : v ∈ Z) (hZX : Z ⊆ X) :
    blocks (H.deleteEdges {s(u, v)}) X = blocks H X := by
  rcases eq_or_ne u v with rfl | huv
  · have : H.deleteEdges {s(u, u)} = H := by
      ext a b
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨fun h => h.1, fun h => ⟨h, fun he => h.ne ?_⟩⟩
      rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    rw [this]
  have hle : H.deleteEdges {s(u, v)} ≤ H := SimpleGraph.deleteEdges_le _
  ext Y
  rw [mem_blocks, mem_blocks]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2.mono hle, fun W hW hg hYW => ?_⟩
    by_cases h : u ∈ W ∧ v ∈ W
    · have := h3 (W ∪ Z) (union_subset hW hZX) (good_union_of_deleteEdge huv hZ huZ hvZ hg h.1 h.2)
        (hYW.trans subset_union_left)
      exact Subset.antisymm (this ▸ subset_union_left) hYW
    · exact h3 W hW (good_deleteEdge_of_not_mem hg h) hYW
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, fun W hW hg hYW => h3 W hW (hg.mono hle) hYW⟩
    by_cases h : u ∈ Y ∧ v ∈ Y
    · have hg := good_union_of_deleteEdge huv hZ huZ hvZ h2 h.1 h.2
      rwa [h3 (Y ∪ Z) (union_subset h1 hZX) (hg.mono hle) subset_union_left] at hg
    · exact good_deleteEdge_of_not_mem h2 h

end Packing
