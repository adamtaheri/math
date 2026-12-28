import Packing.Good

/-! # Critical edge sets (Lemma C and Lemma C') -/

open Finset

set_option linter.unusedSectionVars false

namespace Packing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Bookkeeping: potential and isolated vertices of a block family -/

theorem crit_mem_iso {Q : SimpleGraph V} {A : Finset V} {x : V} :
    x ∈ iso (blocks Q A) A ↔ x ∈ A ∧ ∀ D ∈ blocks Q A, x ∉ D := by
  rw [iso, inside_blocks, mem_filter]

theorem crit_pot (Q : SimpleGraph V) (A : Finset V) :
    pot (blocks Q A) A = (A.card : ℤ) - ∑ D ∈ blocks Q A, (D.card : ℤ) + 2 * (blocks Q A).card
      + (iso (blocks Q A) A).card := by
  rw [pot, pieces, inside_blocks]; push_cast; ring

theorem crit_mem_opairs {M : SimpleGraph V} {X : Finset V} {e : V × V} :
    e ∈ opairs M X ↔ (e.1 ∈ X ∧ e.2 ∈ X) ∧ M.Adj e.1 e.2 := by
  simp only [opairs, mem_filter, mem_product]

/-! ### The key lemma -/

section key
variable {G H : SimpleGraph V} {X A B Z : Finset V} {c x y : V}

/-- `X` minus `c` splits into `A ∋ x` and `B ∋ y`, and `xy` is the only `G`-edge between them. -/
structure CritCut (G : SimpleGraph V) (X A B : Finset V) (c x y : V) : Prop where
  hX : X = insert c (A ∪ B)
  disj : Disjoint A B
  cA : c ∉ A
  cB : c ∉ B
  xA : x ∈ A
  yB : y ∈ B
  adj : G.Adj x y
  only : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = x ∧ b = y

theorem CritCut.symm (h : CritCut G X A B c x y) : CritCut G X B A c y x :=
  ⟨by rw [h.hX, union_comm], h.disj.symm, h.cB, h.cA, h.yB, h.xA, h.adj.symm,
    fun a ha b hb hab => (h.only b hb a ha hab.symm).symm⟩

theorem crit_key_aux1 (h : CritCut G X A B c x y) (hG : Good G X)
    (hB : ∀ a b, G.Adj a b → b ∈ B → H.Adj a b) (hZA : Z ⊆ insert c A) (hxZ : x ∈ Z) (hcZ : c ∈ Z)
    {P R : Finset V} (hP : P.Nonempty) (hR : R.Nonempty) (hd : Disjoint P R) (hs : P ∪ R ⊆ Z ∪ B)
    (hc : ((Z ∪ B) \ (P ∪ R)).card ≤ 1) (hno : ∀ a ∈ P, ∀ b ∈ R, ¬ H.Adj a b)
    (hRZ : ∀ r ∈ R, r ∉ Z) : False := by
  have hdis := disjoint_left.1 hd
  have hAB := disjoint_left.1 h.disj
  have hRB : ∀ r ∈ R, r ∈ B := fun r hr =>
    (mem_union.1 (hs (mem_union_right _ hr))).resolve_left (hRZ r hr)
  have hWX : Z ∪ B ⊆ X := by
    rw [h.hX]
    intro v hv
    rcases mem_union.1 hv with hv | hv
    · rcases mem_insert.1 (hZA hv) with hv | hv
      · exact mem_insert.2 (Or.inl hv)
      · exact mem_insert_of_mem (mem_union_left _ hv)
    · exact mem_insert_of_mem (mem_union_right _ hv)
  set L := (Z ∪ B) \ (P ∪ R) with hL
  obtain ⟨p, hp⟩ := hP
  have key := hG.2 ((X \ R) \ L) R ⟨p, by
      simp only [hL, mem_sdiff, mem_union, not_and, not_not]
      exact ⟨⟨hWX (hs (mem_union_left _ hp)), hdis hp⟩, fun _ => Or.inl hp⟩⟩ hR
    (disjoint_left.2 fun a ha hr => (mem_sdiff.1 (mem_sdiff.1 ha).1).2 hr)
    (union_subset (fun a ha => (mem_sdiff.1 (mem_sdiff.1 ha).1).1)
      ((subset_union_right.trans hs).trans hWX))
    (le_trans (card_le_card (by
      intro a ha
      by_contra hn
      simp only [mem_sdiff, mem_union] at ha
      exact ha.2 (by by_cases hr : a ∈ R; exact Or.inr hr; exact Or.inl ⟨⟨ha.1, hr⟩, hn⟩))) hc)
  obtain ⟨q, hq, r, hr, hqr⟩ := key
  simp only [mem_sdiff] at hq
  have hqP : q ∈ Z ∪ B → q ∈ P := fun hqW => by
    by_contra hn
    exact hq.2 (mem_sdiff.2 ⟨hqW, fun h' => (mem_union.1 h').elim hn hq.1.2⟩)
  have hH := hB q r hqr (hRB r hr)
  have hqX := hq.1.1
  rw [h.hX] at hqX
  rcases mem_insert.1 hqX with hq' | hq'
  · exact hno q (hqP (mem_union_left _ (hq' ▸ hcZ))) r hr hH
  · rcases mem_union.1 hq' with hq' | hq'
    · have := (h.only q hq' r (hRB r hr) hqr).1
      exact hno q (hqP (mem_union_left _ (this ▸ hxZ))) r hr hH
    · exact hno q (hqP (mem_union_right _ hq')) r hr hH

theorem crit_key_aux2 (h : CritCut G X A B c x y) (hG : Good G X)
    (hB : ∀ a b, G.Adj a b → b ∈ B → H.Adj a b) (hZA : Z ⊆ insert c A)
    (h3 : 3 ≤ Z.card) (hZ : Good (H ⊔ SimpleGraph.edge x c) Z)
    {P R : Finset V} (hd : Disjoint P R)
    (hc : ((Z ∪ B) \ (P ∪ R)).card ≤ 1) (hno : ∀ a ∈ P, ∀ b ∈ R, ¬ H.Adj a b)
    (hxP : x ∈ P) (hcR : c ∈ R) (hxZ : x ∈ Z) (hcZ : c ∈ Z) : False := by
  have hdis := disjoint_left.1 hd
  have hAB := disjoint_left.1 h.disj
  have hxc : x ≠ c := fun hh => h.cA (hh ▸ h.xA)
  -- the leftover lies in `B`
  have hw : ∃ w ∈ B, w ∉ P ∧ w ∉ R := by
    by_contra hcon
    push Not at hcon
    have hyR : y ∉ R := fun hy => hno x hxP y hy (hB x y h.adj h.yB)
    have hyP : y ∈ P := by by_contra hn; exact hyR (hcon y h.yB hn)
    obtain ⟨p, hp, q, hq, hpq⟩ := hG.2 (P ∩ B) ((X \ (P ∩ B)).erase x) ⟨y, mem_inter.2 ⟨hyP, h.yB⟩⟩
      ⟨c, by
        rw [h.hX]
        simp only [mem_erase, mem_sdiff, mem_inter, mem_insert, true_or, true_and, not_and]
        exact ⟨hxc.symm, fun _ => h.cB⟩⟩
      (disjoint_left.2 fun a ha hr => (mem_sdiff.1 (mem_of_mem_erase hr)).2 ha)
      (union_subset (by rw [h.hX]; exact inter_subset_right.trans (subset_union_right.trans (subset_insert _ _)))
        ((erase_subset _ _).trans sdiff_subset))
      (by
        refine le_trans (card_le_card (t := {x}) ?_) (card_singleton x).le
        intro a ha
        simp only [mem_sdiff, mem_union, mem_erase, mem_singleton] at ha ⊢
        tauto)
    have hpP := (mem_inter.1 hp).1
    have hpB := (mem_inter.1 hp).2
    obtain ⟨hqx, hq⟩ := mem_erase.1 hq
    obtain ⟨hqX, hq⟩ := mem_sdiff.1 hq
    have hH := (hB q p hpq.symm hpB).symm
    rw [h.hX] at hqX
    rcases mem_insert.1 hqX with hq' | hq'
    · exact hno p hpP q (hq' ▸ hcR) hH
    · rcases mem_union.1 hq' with hq' | hq'
      · exact hqx (h.only q hq' p hpB hpq.symm).1
      · exact hno p hpP q (hcon q hq' fun hqP => hq (mem_inter.2 ⟨hqP, hq'⟩)) hH
  obtain ⟨w, hwB, hwP, hwR⟩ := hw
  have hZcov : ∀ z ∈ Z, z ∈ P ∨ z ∈ R := by
    intro z hz
    by_contra hn
    have : z = w := card_le_one.1 hc z (mem_sdiff.2 ⟨mem_union_left _ hz, fun h' => hn (mem_union.1 h')⟩) w
      (mem_sdiff.2 ⟨mem_union_right _ hwB, fun h' => (mem_union.1 h').elim hwP hwR⟩)
    subst this
    rcases mem_insert.1 (hZA hz) with h' | h'
    · exact h.cB (h' ▸ hwB)
    · exact hAB h' hwB
  obtain ⟨z, hz, hzn⟩ : ∃ z ∈ Z, z ∉ ({x, c} : Finset V) := by
    by_contra hcon
    push Not at hcon
    have := card_le_card (show Z ⊆ {x, c} from hcon)
    have := card_le_two (a := x) (b := c)
    omega
  simp only [mem_insert, mem_singleton, not_or] at hzn
  rcases hZcov z hz with hzP | hzR
  · obtain ⟨a, ha, b, hb, hab⟩ := hZ.2 ((Z ∩ P).erase x) (Z ∩ R)
      ⟨z, mem_erase.2 ⟨hzn.1, mem_inter.2 ⟨hz, hzP⟩⟩⟩ ⟨c, mem_inter.2 ⟨hcZ, hcR⟩⟩
      (disjoint_left.2 fun a ha hr => hdis (mem_inter.1 (mem_of_mem_erase ha)).2 (mem_inter.1 hr).2)
      (union_subset ((erase_subset _ _).trans inter_subset_left) inter_subset_left)
      (by
        refine le_trans (card_le_card (t := {x}) ?_) (card_singleton x).le
        intro a ha
        simp only [mem_sdiff, mem_union, mem_erase, mem_inter, mem_singleton] at ha ⊢
        have := hZcov a ha.1
        tauto)
    obtain ⟨hax, ha⟩ := mem_erase.1 ha
    have haP := (mem_inter.1 ha).2
    have hbR := (mem_inter.1 hb).2
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hab
    rcases hab with hab | ⟨⟨h1, _⟩ | ⟨h1, _⟩, _⟩
    · exact hno a haP b hbR hab
    · exact hax h1
    · exact hdis haP (h1 ▸ hcR)
  · obtain ⟨a, ha, b, hb, hab⟩ := hZ.2 (Z ∩ P) ((Z ∩ R).erase c)
      ⟨x, mem_inter.2 ⟨hxZ, hxP⟩⟩ ⟨z, mem_erase.2 ⟨hzn.2, mem_inter.2 ⟨hz, hzR⟩⟩⟩
      (disjoint_left.2 fun a ha hr => hdis (mem_inter.1 ha).2 (mem_inter.1 (mem_of_mem_erase hr)).2)
      (union_subset inter_subset_left ((erase_subset _ _).trans inter_subset_left))
      (by
        refine le_trans (card_le_card (t := {c}) ?_) (card_singleton c).le
        intro a ha
        simp only [mem_sdiff, mem_union, mem_erase, mem_inter, mem_singleton] at ha ⊢
        have := hZcov a ha.1
        tauto)
    obtain ⟨hbc, hb⟩ := mem_erase.1 hb
    have haP := (mem_inter.1 ha).2
    have hbR := (mem_inter.1 hb).2
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hab
    rcases hab with hab | ⟨⟨_, h1⟩ | ⟨h1, _⟩, _⟩
    · exact hno a haP b hbR hab
    · exact hbc h1
    · exact hdis haP (h1 ▸ hcR)

/-- KEY LEMMA -/
theorem crit_key (h : CritCut G X A B c x y) (hG : Good G X)
    (hB : ∀ a b, G.Adj a b → b ∈ B → H.Adj a b) (hZA : Z ⊆ insert c A)
    (h3 : 3 ≤ Z.card) (hZ : Good (H ⊔ SimpleGraph.edge x c) Z) (hxZ : x ∈ Z) (hcZ : c ∈ Z) :
    Good H (Z ∪ B) := by
  refine ⟨le_trans (by omega) (card_le_card subset_union_left), ?_⟩
  intro P R hP hR hd hs hc
  by_contra hno
  push Not at hno
  have hno' : ∀ a ∈ R, ∀ b ∈ P, ¬ H.Adj a b := fun a ha b hb hab => hno b hb a ha hab.symm
  have hs' : R ∪ P ⊆ Z ∪ B := by rwa [union_comm]
  have hc' : ((Z ∪ B) \ (R ∪ P)).card ≤ 1 := by rwa [union_comm R P]
  by_cases hRZ : ∀ r ∈ R, r ∉ Z
  · exact crit_key_aux1 h hG hB hZA hxZ hcZ hP hR hd hs hc hno hRZ
  by_cases hPZ : ∀ r ∈ P, r ∉ Z
  · exact crit_key_aux1 h hG hB hZA hxZ hcZ hR hP hd.symm hs' hc' hno' hPZ
  push Not at hRZ hPZ
  obtain ⟨r, hr, hrZ⟩ := hRZ
  obtain ⟨p, hp, hpZ⟩ := hPZ
  obtain ⟨a, ha, b, hb, hab⟩ := hZ.2 (Z ∩ P) (Z ∩ R) ⟨p, mem_inter.2 ⟨hpZ, hp⟩⟩ ⟨r, mem_inter.2 ⟨hrZ, hr⟩⟩
    (disjoint_left.2 fun a ha hr => disjoint_left.1 hd (mem_inter.1 ha).2 (mem_inter.1 hr).2)
    (union_subset inter_subset_left inter_subset_left)
    (le_trans (card_le_card (by
      intro a ha
      simp only [mem_sdiff, mem_union, mem_inter] at ha ⊢
      tauto)) hc)
  have haP := (mem_inter.1 ha).2
  have hbR := (mem_inter.1 hb).2
  rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hab
  rcases hab with hab | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩
  · exact hno a haP b hbR hab
  · exact crit_key_aux2 h hG hB hZA h3 hZ hd hc hno (h1 ▸ haP) (h2 ▸ hbR) hxZ hcZ
  · exact crit_key_aux2 h hG hB hZA h3 hZ hd.symm hc' hno' (h2 ▸ hbR) (h1 ▸ haP) hxZ hcZ

/-- One side of the cut, with the virtual edge `xc`, is good. -/
theorem crit_side_good (h : CritCut G X A B c x y) (hG : Good G X) :
    Good (G ⊔ SimpleGraph.edge x c) (insert c A) := by
  have hxc : x ≠ c := fun hh => h.cA (hh ▸ h.xA)
  have hAB := disjoint_left.1 h.disj
  refine ⟨?_, ?_⟩
  · rw [card_insert_of_notMem h.cA]
    have := card_pos.2 ⟨x, h.xA⟩
    omega
  -- main step: `B` goes to the side `P`, whose complement does not contain `x` unless `c ∈ P`
  have main : ∀ P R : Finset V, P.Nonempty → R.Nonempty → Disjoint P R → P ∪ R ⊆ insert c A →
      (insert c A \ (P ∪ R)).card ≤ 1 → c ∉ R → (x ∈ R → c ∈ P) →
      ∃ a ∈ P, ∃ b ∈ R, (G ⊔ SimpleGraph.edge x c).Adj a b := by
    intro P R hP hR hd hs hc hcR hxR
    have hRA : ∀ r ∈ R, r ∈ A := fun r hr =>
      (mem_insert.1 (hs (mem_union_right _ hr))).resolve_left fun h' => hcR (h' ▸ hr)
    have hsX : insert c A ⊆ X := by rw [h.hX]; exact insert_subset_insert _ subset_union_left
    obtain ⟨a, ha, b, hb, hab⟩ := hG.2 (P ∪ B) R (hP.mono subset_union_left) hR
      (disjoint_union_left.2 ⟨hd, disjoint_left.2 fun b hb hr => hAB (hRA b hr) hb⟩)
      (union_subset (union_subset ((subset_union_left.trans hs).trans hsX)
        (by rw [h.hX]; exact subset_union_right.trans (subset_insert _ _)))
        ((subset_union_right.trans hs).trans hsX))
      (le_trans (card_le_card (by
        rw [h.hX]
        intro a ha
        simp only [mem_sdiff, mem_union, mem_insert] at ha ⊢
        tauto)) hc)
    rcases mem_union.1 ha with ha | ha
    · exact ⟨a, ha, b, hb, Or.inl hab⟩
    · have hbx := (h.only b (hRA b hb) a ha hab.symm).1
      subst hbx
      refine ⟨c, hxR hb, b, hb, ?_⟩
      rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hxc.symm⟩
  intro P R hP hR hd hs hc
  have hsw : (∃ a ∈ R, ∃ b ∈ P, (G ⊔ SimpleGraph.edge x c).Adj a b) →
      ∃ a ∈ P, ∃ b ∈ R, (G ⊔ SimpleGraph.edge x c).Adj a b := by
    rintro ⟨a, ha, b, hb, hab⟩; exact ⟨b, hb, a, ha, hab.symm⟩
  have hdis := disjoint_left.1 hd
  have hs' : R ∪ P ⊆ insert c A := by rwa [union_comm]
  have hc' : (insert c A \ (R ∪ P)).card ≤ 1 := by rwa [union_comm R P]
  by_cases hcP : c ∈ P
  · exact main P R hP hR hd hs hc (hdis hcP) fun _ => hcP
  by_cases hcR : c ∈ R
  · exact hsw (main R P hR hP hd.symm hs' hc' hcP fun _ => hcR)
  by_cases hxR : x ∈ R
  · exact hsw (main R P hR hP hd.symm hs' hc' hcP fun hxP => (hdis hxP hxR).elim)
  · exact main P R hP hR hd hs hc hcR fun h' => (hxR h').elim

end key

/-! ### Criticality passes to one side of the cut with the virtual edge -/

theorem Critical.mono {Q M : SimpleGraph V} {X Y : Finset V} (hc : Critical Q M X) (h : Y ⊆ X) :
    Critical Q M Y := fun u hu v hv huv Z hZ => hc u (h hu) v (h hv) huv Z (hZ.trans h)

theorem crit_side_critical {Q M : SimpleGraph V} {X A B : Finset V} {c x y : V}
    (h : CritCut (Q ⊔ M) X A B c x y) (hG : Good (Q ⊔ M) X) (hc : Critical Q M X) (h2 : 2 ≤ A.card) :
    Critical (Q ⊔ SimpleGraph.edge x c) M (insert c A) := by
  have hsX : insert c A ⊆ X := by rw [h.hX]; exact insert_subset_insert _ subset_union_left
  have hBX : B ⊆ X := by rw [h.hX]; exact subset_union_right.trans (subset_insert _ _)
  have hAB := disjoint_left.1 h.disj
  -- the key lemma applied with the edge `uv` of `M` deleted
  have key : ∀ u v, M.Adj u v → ∀ Z ⊆ insert c A, u ∈ Z → v ∈ Z → x ∈ Z → c ∈ Z → 3 ≤ Z.card →
      ¬ Good ((Q ⊔ M.deleteEdges {s(u, v)}) ⊔ SimpleGraph.edge x c) Z := by
    intro u v huv Z hZ hu hv hx hcZ h3 hgood
    refine hc u (hsX (hZ hu)) v (hsX (hZ hv)) huv (Z ∪ B) (union_subset (hZ.trans hsX) hBX)
      (mem_union_left _ hu) (mem_union_left _ hv) (crit_key h hG ?_ hZ h3 hgood hx hcZ)
    intro a b hab hb
    rcases hab with hab | hab
    · exact Or.inl hab
    · refine Or.inr ?_
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hab, fun he => ?_⟩
      have hbA : b ∉ insert c A := fun hh =>
        (mem_insert.1 hh).elim (fun hh => h.cB (hh ▸ hb)) fun hh => hAB hh hb
      have : b ∈ s(u, v) := by
        rw [← Set.mem_singleton_iff.1 he]; exact Sym2.mem_mk_right a b
      rcases Sym2.mem_iff.1 this with hh | hh
      · exact hbA (hh ▸ hZ hu)
      · exact hbA (hh ▸ hZ hv)
  have hcomm : ∀ N : SimpleGraph V, (Q ⊔ SimpleGraph.edge x c) ⊔ N = (Q ⊔ N) ⊔ SimpleGraph.edge x c :=
    fun N => sup_right_comm _ _ _
  have hA3 : 3 ≤ (insert c A).card := by rw [card_insert_of_notMem h.cA]; omega
  have hxA : x ∈ insert c A := mem_insert_of_mem h.xA
  have hcA : c ∈ insert c A := mem_insert_self _ _
  have hxc : x ≠ c := fun hh => h.cA (hh ▸ h.xA)
  intro u hu v hv huv Z hZ huZ hvZ hgood
  rw [hcomm] at hgood
  by_cases hxcZ : x ∈ Z ∧ c ∈ Z
  · by_cases h3 : 3 ≤ Z.card
    · exact key u v huv Z hZ huZ hvZ hxcZ.1 hxcZ.2 h3 hgood
    · -- `uv = xc`
      have hZ2 : ({x, c} : Finset V) = Z := eq_of_subset_of_card_le
        (insert_subset hxcZ.1 (singleton_subset_iff.2 hxcZ.2)) (by rw [card_pair hxc]; omega)
      have huvxc : s(u, v) = s(x, c) := by
        rw [← hZ2] at huZ hvZ
        simp only [mem_insert, mem_singleton] at huZ hvZ
        have := huv.ne
        rcases huZ with rfl | rfl <;> rcases hvZ with rfl | rfl
        · exact absurd rfl this
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl this
      refine key u v huv _ subset_rfl hu hv hxA hcA hA3 ((crit_side_good h hG).mono ?_)
      intro a b hab
      rw [SimpleGraph.sup_adj, SimpleGraph.sup_adj] at hab
      rw [SimpleGraph.sup_adj, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj]
      rcases hab with (hab | hab) | hab
      · exact Or.inl (Or.inl hab)
      · by_cases he : s(a, b) = s(u, v)
        · refine Or.inr ((SimpleGraph.edge_adj ..).2 ⟨?_, hab.ne⟩)
          rw [huvxc] at he
          exact Sym2.eq_iff.1 he
        · exact Or.inl (Or.inr ⟨hab, he⟩)
      · exact Or.inr hab
  · refine hc u (hsX hu) v (hsX hv) huv Z (hZ.trans hsX) huZ hvZ ⟨hgood.1, ?_⟩
    intro P R hP hR hd hs hcard
    obtain ⟨a, ha, b, hb, hab⟩ := hgood.2 P R hP hR hd hs hcard
    refine ⟨a, ha, b, hb, ?_⟩
    rcases hab with hab | hab
    · exact hab
    · exfalso
      have haZ := hs (mem_union_left _ ha)
      have hbZ := hs (mem_union_right _ hb)
      rcases ((SimpleGraph.edge_adj ..).1 hab).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxcZ ⟨haZ, hbZ⟩
      · exact hxcZ ⟨hbZ, haZ⟩

/-! ### Adding an edge to `Q` -/

open Classical in
theorem crit_pot_addEdge (Q : SimpleGraph V) {A : Finset V} {x c : V} (hx : x ∈ A) (hcA : c ∈ A) (hxc : x ≠ c) :
    pot (blocks (Q ⊔ SimpleGraph.edge x c) A) A + (if c ∈ iso (blocks Q A) A then 1 else 0)
      ≤ pot (blocks Q A) A := by
  set Q' := Q ⊔ SimpleGraph.edge x c with hQ'
  have hle : Q ≤ Q' := le_sup_left
  have hadj : Q'.Adj x c := Or.inr ((SimpleGraph.edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, hxc⟩)
  obtain ⟨E, hE, hxcE⟩ := exists_block (X := A) (insert_subset hx (singleton_subset_iff.2 hcA)) (good_pair hadj)
  have hxE : x ∈ E := hxcE (mem_insert_self _ _)
  have hcE : c ∈ E := hxcE (mem_insert_of_mem (mem_singleton_self _))
  have hEm := mem_blocks.1 hE
  -- good sets of `Q'` not containing both ends are good for `Q`
  have hback : ∀ D, Good Q' D → ¬ (x ∈ D ∧ c ∈ D) → Good Q D := by
    intro D hD hn
    refine ⟨hD.1, fun P R hP hR hd hs hcard => ?_⟩
    obtain ⟨a, ha, b, hb, hab⟩ := hD.2 P R hP hR hd hs hcard
    refine ⟨a, ha, b, hb, ?_⟩
    rcases hab with hab | hab
    · exact hab
    · exfalso
      have haZ := hs (mem_union_left _ ha)
      have hbZ := hs (mem_union_right _ hb)
      rcases ((SimpleGraph.edge_adj ..).1 hab).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hn ⟨haZ, hbZ⟩
      · exact hn ⟨hbZ, haZ⟩
  have hother : ∀ D ∈ blocks Q' A, D ≠ E → Good Q D := by
    intro D hD hne
    refine hback D (mem_blocks.1 hD).2.1 fun hh => hne ?_
    exact (blocks_forest Q' A).eq_of_mem hD hE hxc hh.1 hh.2 hxE hcE
  set S := (blocks Q A).filter (· ⊆ E) with hS
  set O := (blocks Q' A).erase E with hO
  have hOsub : ∀ D ∈ O, D ∈ blocks Q A := by
    intro D hD
    obtain ⟨hne, hD⟩ := mem_erase.1 hD
    have hDm := mem_blocks.1 hD
    exact mem_blocks.2 ⟨hDm.1, hother D hD hne, fun Z hZ hg hDZ => hDm.2.2 Z hZ (hg.mono hle) hDZ⟩
  have hdisj : Disjoint S O := by
    refine disjoint_left.2 fun D hD hDO => ?_
    obtain ⟨hne, hDO⟩ := mem_erase.1 hDO
    exact hne ((mem_blocks.1 hDO).2.2 E hEm.1 hEm.2.1 (mem_filter.1 hD).2).symm
  have hunion : blocks Q A = S ∪ O := by
    ext D
    refine ⟨fun hD => ?_, fun hD => (mem_union.1 hD).elim (fun h => (mem_filter.1 h).1) (hOsub D)⟩
    have hDm := mem_blocks.1 hD
    obtain ⟨D', hD', hDD'⟩ := exists_block hDm.1 (hDm.2.1.mono hle)
    by_cases h : D' = E
    · exact mem_union_left _ (mem_filter.2 ⟨hD, h ▸ hDD'⟩)
    · have := hDm.2.2 D' (mem_blocks.1 hD').1 (hother D' hD' h) hDD'
      subst this
      exact mem_union_right _ (mem_erase.2 ⟨h, hD'⟩)
  have hins : blocks Q' A = insert E O := (insert_erase hE).symm
  have hEO : E ∉ O := notMem_erase _ _
  -- isolated vertices
  have hiso : iso (blocks Q' A) A ⊆ iso (blocks Q A) A := by
    intro v hv
    rw [crit_mem_iso] at hv ⊢
    refine ⟨hv.1, fun D hD hvD => ?_⟩
    have hDm := mem_blocks.1 hD
    obtain ⟨D', hD', hDD'⟩ := exists_block hDm.1 (hDm.2.1.mono hle)
    exact hv.2 D' hD' (hDD' hvD)
  have hisoc : (iso (blocks Q' A) A).card + (if c ∈ iso (blocks Q A) A then 1 else 0)
      ≤ (iso (blocks Q A) A).card := by
    split_ifs with h
    · have hcn : c ∉ iso (blocks Q' A) A := fun hh => (crit_mem_iso.1 hh).2 E hE hcE
      rw [← card_insert_of_notMem hcn]
      exact card_le_card (insert_subset h hiso)
    · simpa using card_le_card hiso
  -- the forest inequality for `S`
  have hSsum : (∑ D ∈ S, (D.card : ℤ)) + 2 ≤ E.card + 2 * S.card := by
    rcases S.eq_empty_or_nonempty with h | h
    · rw [h]; have := hEm.2.1.1; simp; exact_mod_cast this
    · have h1 := (blocks_forest Q A).2 S (filter_subset _ _) h
      have h2 : (S.biUnion id).card ≤ E.card :=
        card_le_card (biUnion_subset.2 fun D hD => (mem_filter.1 hD).2)
      have h3 := card_pos.2 h
      have h4 : (∑ D ∈ S, (D.card : ℤ)) = ((∑ D ∈ S, D.card : ℕ) : ℤ) := by push_cast; rfl
      rw [h4]; omega
  rw [crit_pot, crit_pot]
  have e1 : (∑ D ∈ blocks Q A, (D.card : ℤ)) = ∑ D ∈ S, (D.card : ℤ) + ∑ D ∈ O, (D.card : ℤ) := by
    rw [hunion, sum_union hdisj]
  have e2 : (blocks Q A).card = S.card + O.card := by rw [hunion, card_union_of_disjoint hdisj]
  have e3 : (∑ D ∈ blocks Q' A, (D.card : ℤ)) = E.card + ∑ D ∈ O, (D.card : ℤ) := by
    rw [hins, sum_insert hEO]
  have e4 : (blocks Q' A).card = O.card + 1 := by rw [hins, card_insert_of_notMem hEO]
  rw [e1, e2, e3, e4]
  have : ((iso (blocks Q' A) A).card : ℤ) + (if c ∈ iso (blocks Q A) A then 1 else 0)
      ≤ (iso (blocks Q A) A).card := by
    split_ifs at hisoc ⊢ <;> exact_mod_cast hisoc
  push_cast
  linarith

/-! ### Splitting along a cut -/

section split
variable {Q : SimpleGraph V} {A B : Finset V}

theorem crit_blocks_union (hno : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ Q.Adj a b) (h1 : (A ∩ B).card ≤ 1) :
    blocks Q (A ∪ B) = blocks Q A ∪ blocks Q B ∧ Disjoint (blocks Q A) (blocks Q B) := by
  have hside : ∀ D ⊆ A ∪ B, Good Q D → D ⊆ A ∨ D ⊆ B := by
    intro D hD hg
    by_contra hn
    push Not at hn
    obtain ⟨⟨b, hbD, hbA⟩, ⟨a, haD, haB⟩⟩ := And.intro (not_subset.1 hn.1) (not_subset.1 hn.2)
    have haA := (mem_union.1 (hD haD)).resolve_right haB
    have hbB := (mem_union.1 (hD hbD)).resolve_left hbA
    obtain ⟨p, hp, q, hq, hpq⟩ := hg.2 (D ∩ (A \ B)) (D ∩ (B \ A))
      ⟨a, mem_inter.2 ⟨haD, mem_sdiff.2 ⟨haA, haB⟩⟩⟩ ⟨b, mem_inter.2 ⟨hbD, mem_sdiff.2 ⟨hbB, hbA⟩⟩⟩
      (disjoint_left.2 fun v hv hv' =>
        (mem_sdiff.1 (mem_inter.1 hv).2).2 (mem_sdiff.1 (mem_inter.1 hv').2).1)
      (union_subset inter_subset_left inter_subset_left)
      (le_trans (card_le_card (by
        intro v hv
        have := fun h => mem_union.1 (@hD v h)
        simp only [mem_sdiff, mem_union, mem_inter] at hv ⊢
        tauto)) h1)
    exact hno p (mem_inter.1 hp).2 q (mem_inter.1 hq).2 hpq
  have hnot : ∀ D, Good Q D → D ⊆ A → D ⊆ B → False := by
    intro D hg hA hB
    have := card_le_card (subset_inter hA hB)
    have := hg.1
    omega
  refine ⟨?_, disjoint_left.2 fun D hA hB =>
    hnot D (mem_blocks.1 hA).2.1 (mem_blocks.1 hA).1 (mem_blocks.1 hB).1⟩
  ext D
  rw [mem_union, mem_blocks, mem_blocks, mem_blocks]
  constructor
  · rintro ⟨hs, hg, hmax⟩
    rcases hside D hs hg with h | h
    · exact Or.inl ⟨h, hg, fun Z hZ => hmax Z (hZ.trans subset_union_left)⟩
    · exact Or.inr ⟨h, hg, fun Z hZ => hmax Z (hZ.trans subset_union_right)⟩
  · rintro (⟨hs, hg, hmax⟩ | ⟨hs, hg, hmax⟩)
    · refine ⟨hs.trans subset_union_left, hg, fun Z hZ hgZ hDZ => ?_⟩
      rcases hside Z hZ hgZ with h | h
      · exact hmax Z h hgZ hDZ
      · exact (hnot D hg hs (hDZ.trans h)).elim
    · refine ⟨hs.trans subset_union_right, hg, fun Z hZ hgZ hDZ => ?_⟩
      rcases hside Z hZ hgZ with h | h
      · exact (hnot D hg (hDZ.trans h) hs).elim
      · exact hmax Z h hgZ hDZ

theorem crit_pot_union (hno : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ Q.Adj a b) (h1 : (A ∩ B).card ≤ 1) :
    pot (blocks Q A) A + pot (blocks Q B) B + (iso (blocks Q (A ∪ B)) (A ∪ B)).card
      = pot (blocks Q (A ∪ B)) (A ∪ B) + (A ∩ B).card
        + (iso (blocks Q A) A).card + (iso (blocks Q B) B).card := by
  obtain ⟨hu, hd⟩ := crit_blocks_union hno h1
  have e0 : ((A ∪ B).card : ℤ) + (A ∩ B).card = A.card + B.card := by
    exact_mod_cast card_union_add_card_inter A B
  have e1 : ∑ D ∈ blocks Q (A ∪ B), (D.card : ℤ)
      = ∑ D ∈ blocks Q A, (D.card : ℤ) + ∑ D ∈ blocks Q B, (D.card : ℤ) := by rw [hu, sum_union hd]
  have e2 : ((blocks Q (A ∪ B)).card : ℤ) = (blocks Q A).card + (blocks Q B).card := by
    rw [hu, card_union_of_disjoint hd]; push_cast; rfl
  rw [crit_pot, crit_pot, crit_pot, e1, e2]
  linarith

theorem crit_mem_iso_union (hno : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ Q.Adj a b) (h1 : (A ∩ B).card ≤ 1) {v : V} :
    v ∈ iso (blocks Q (A ∪ B)) (A ∪ B) ↔
      (v ∈ A ∨ v ∈ B) ∧ (v ∈ A → v ∈ iso (blocks Q A) A) ∧ (v ∈ B → v ∈ iso (blocks Q B) B) := by
  rw [crit_mem_iso, crit_mem_iso, crit_mem_iso, (crit_blocks_union hno h1).1, mem_union]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h, fun hA => ⟨hA, fun D hD => h' D (mem_union_left _ hD)⟩,
      fun hB => ⟨hB, fun D hD => h' D (mem_union_right _ hD)⟩⟩
  · rintro ⟨h, hA, hB⟩
    refine ⟨h, fun D hD hv => ?_⟩
    rcases mem_union.1 hD with hD | hD
    · exact (hA ((mem_blocks.1 hD).1 hv)).2 D hD hv
    · exact (hB ((mem_blocks.1 hD).1 hv)).2 D hD hv

/-- Weak form: used when there is no edge at all across the cut. -/
theorem crit_pot_union_le (hno : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ Q.Adj a b) (h1 : (A ∩ B).card ≤ 1) :
    pot (blocks Q A) A + pot (blocks Q B) B ≤ pot (blocks Q (A ∪ B)) (A ∪ B) + 2 * (A ∩ B).card := by
  have h := crit_pot_union hno h1
  set IA := iso (blocks Q A) A
  set IB := iso (blocks Q B) B
  set IX := iso (blocks Q (A ∪ B)) (A ∪ B)
  have hIA : IA ⊆ A := fun v hv => (crit_mem_iso.1 hv).1
  have hIB : IB ⊆ B := fun v hv => (crit_mem_iso.1 hv).1
  have h2 : IA ∪ IB ⊆ IX ∪ ((A ∩ B) \ (IA ∩ IB)) := by
    intro v hv
    have hX := (crit_mem_iso_union hno h1 (v := v)).2
    by_cases hh : v ∈ IA ∧ v ∈ IB
    · exact mem_union_left _ (hX ⟨Or.inl (hIA hh.1), fun _ => hh.1, fun _ => hh.2⟩)
    by_cases hb : v ∈ A ∧ v ∈ B
    · exact mem_union_right _ (mem_sdiff.2 ⟨mem_inter.2 hb, fun h' => hh (mem_inter.1 h')⟩)
    rcases mem_union.1 hv with hv | hv
    · exact mem_union_left _ (hX ⟨Or.inl (hIA hv), fun _ => hv, fun h' => (hb ⟨hIA hv, h'⟩).elim⟩)
    · exact mem_union_left _ (hX ⟨Or.inr (hIB hv), fun h' => (hb ⟨h', hIB hv⟩).elim, fun _ => hv⟩)
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  have h4 := card_union_add_card_inter IA IB
  have h5 := card_sdiff_add_card_eq_card (inter_subset_inter hIA hIB)
  omega

open Classical in
/-- Strong form: the two sides share exactly the vertex `c`. -/
theorem crit_pot_union_le' (hno : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ Q.Adj a b) {c : V} (h1 : A ∩ B = {c}) :
    pot (blocks Q A) A + pot (blocks Q B) B ≤ pot (blocks Q (A ∪ B)) (A ∪ B) + 1
      + (if c ∈ iso (blocks Q A) A then 1 else 0) + (if c ∈ iso (blocks Q B) B then 1 else 0) := by
  have h1' : (A ∩ B).card ≤ 1 := by rw [h1, card_singleton]
  have h := crit_pot_union hno h1'
  have hc1 : (A ∩ B).card = 1 := by rw [h1, card_singleton]
  set IA := iso (blocks Q A) A
  set IB := iso (blocks Q B) B
  set IX := iso (blocks Q (A ∪ B)) (A ∪ B)
  have hIA : IA ⊆ A := fun v hv => (crit_mem_iso.1 hv).1
  have hIB : IB ⊆ B := fun v hv => (crit_mem_iso.1 hv).1
  have hAB : ∀ v, v ∈ A → v ∈ B → v = c := fun v hA hB => mem_singleton.1 (h1 ▸ mem_inter.2 ⟨hA, hB⟩)
  have h2 : IA.erase c ∪ IB.erase c ⊆ IX := by
    intro v hv
    have hX := (crit_mem_iso_union hno h1' (v := v)).2
    rcases mem_union.1 hv with hv | hv
    · obtain ⟨hvc, hv⟩ := mem_erase.1 hv
      exact hX ⟨Or.inl (hIA hv), fun _ => hv, fun h' => (hvc (hAB v (hIA hv) h')).elim⟩
    · obtain ⟨hvc, hv⟩ := mem_erase.1 hv
      exact hX ⟨Or.inr (hIB hv), fun h' => (hvc (hAB v h' (hIB hv))).elim, fun _ => hv⟩
  have h2' : Disjoint (IA.erase c) (IB.erase c) := disjoint_left.2 fun v hv hv' =>
    (mem_erase.1 hv).1 (hAB v (hIA (mem_erase.1 hv).2) (hIB (mem_erase.1 hv').2))
  have h3 := card_le_card h2
  rw [card_union_of_disjoint h2', card_erase_eq_ite, card_erase_eq_ite] at h3
  split_ifs at h3 ⊢ <;> omega

end split

/-! ### The induction -/

open Classical in
/-- The claim for one side `A ∪ {c}` of the cut, given the induction hypothesis. -/
theorem crit_side_bound {Q M : SimpleGraph V} {X A B : Finset V} {c x y : V}
    (h : CritCut (Q ⊔ M) X A B c x y) (hG : Good (Q ⊔ M) X) (hc : Critical Q M X)
    (ih : ∀ Q' : SimpleGraph V, Critical Q' M (insert c A) →
      ((opairs M (insert c A)).card : ℤ) + 4 ≤ 2 * pot (blocks Q' (insert c A)) (insert c A)) :
    ((opairs M (insert c A)).card : ℤ) + 4 + 2 * (if c ∈ iso (blocks Q (insert c A)) (insert c A) then 1 else 0)
      ≤ 2 * pot (blocks Q (insert c A)) (insert c A) := by
  have hxc : x ≠ c := fun hh => h.cA (hh ▸ h.xA)
  have hsX : insert c A ⊆ X := by rw [h.hX]; exact insert_subset_insert _ subset_union_left
  have hxA : x ∈ insert c A := mem_insert_of_mem h.xA
  have hcA : c ∈ insert c A := mem_insert_self _ _
  by_cases h2 : 2 ≤ A.card
  · have h1 := ih _ (crit_side_critical h hG hc h2)
    have h3 := crit_pot_addEdge Q hxA hcA hxc
    linarith
  · have hA : A = {x} := by
      have := card_pos.2 ⟨x, h.xA⟩
      obtain ⟨z, hz⟩ := card_eq_one.1 (show A.card = 1 by omega)
      rw [hz, mem_singleton.1 (hz ▸ h.xA : x ∈ ({z} : Finset V))]
    by_cases hQ : Q.Adj x c
    · -- `Q`-adjacent: no `M`-edge, `c` not isolated
      have hg : Good Q (insert c A) := by rw [hA]; exact good_pair hQ.symm
      have hop : opairs M (insert c A) = ∅ := by
        refine eq_empty_of_forall_notMem fun e he => ?_
        obtain ⟨⟨h1, h2⟩, h3⟩ := crit_mem_opairs.1 he
        exact hc _ (hsX h1) _ (hsX h2) h3 _ hsX h1 h2 (hg.mono le_sup_left)
      have hiso : iso (blocks Q (insert c A)) (insert c A) = ∅ := by
        refine eq_empty_of_forall_notMem fun v hv => ?_
        rw [crit_mem_iso, blocks_eq_singleton hg] at hv
        exact hv.2 _ (mem_singleton_self _) hv.1
      have := two_le_pot (blocks_forest Q (insert c A)) ⟨c, hcA⟩
      rw [hop, hiso]
      simp only [card_empty, notMem_empty, ite_false]
      push_cast
      linarith
    · have hcard : (insert c A).card = 2 := by rw [hA, card_pair hxc.symm]
      have hb : blocks Q (insert c A) = ∅ := by
        refine eq_empty_of_forall_notMem fun D hD => ?_
        have hDm := mem_blocks.1 hD
        have hDe : D = insert c A := eq_of_subset_of_card_le hDm.1 (by rw [hcard]; exact hDm.2.1.1)
        have hg := hDm.2.1
        rw [hDe, hA] at hg
        obtain ⟨a, ha, b, hb, hab⟩ := hg.2 {x} {c} (singleton_nonempty _) (singleton_nonempty _)
          (disjoint_singleton.2 hxc) (by intro v; simp only [mem_union, mem_insert, mem_singleton]; tauto)
          (le_trans (card_le_card (t := ∅) (by
            intro v; simp only [mem_sdiff, mem_union, mem_insert, mem_singleton]; tauto)) (by simp))
        rw [mem_singleton.1 ha, mem_singleton.1 hb] at hab
        exact hQ hab
      have hiso : iso (blocks Q (insert c A)) (insert c A) = insert c A := by
        ext v
        rw [crit_mem_iso, hb]
        simp
      have hop : (opairs M (insert c A)).card ≤ 2 := by
        refine (card_le_card (t := {(x, c), (c, x)}) ?_).trans card_le_two
        rintro ⟨a, b⟩ he
        obtain ⟨⟨h1, h2⟩, h3⟩ := crit_mem_opairs.1 he
        have := h3.ne
        simp only [hA, mem_insert, mem_singleton, Prod.mk.injEq] at h1 h2 this ⊢
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all
      rw [crit_pot, hiso, hb, ite_eq_left hcA, hcard]
      simp only [sum_empty, card_empty]
      push_cast
      have : ((opairs M (insert c A)).card : ℤ) ≤ 2 := by exact_mod_cast hop
      linarith

/-- The `M`-edges of `X = A ∪ B` when at most the edge `xy` joins the two sides. -/
theorem crit_opairs_cover {M : SimpleGraph V} {X A B : Finset V} {x y : V} (hX : X = A ∪ B)
    (h : ∀ a ∈ A \ B, ∀ b ∈ B \ A, M.Adj a b → a = x ∧ b = y) :
    (opairs M X).card ≤ (opairs M A).card + (opairs M B).card + 2 := by
  have hsub : opairs M X ⊆ (opairs M A ∪ opairs M B) ∪ {(x, y), (y, x)} := by
    rintro ⟨a, b⟩ he
    obtain ⟨⟨ha, hb⟩, hab⟩ := crit_mem_opairs.1 he
    by_cases h1 : a ∈ A ∧ b ∈ A
    · exact mem_union_left _ (mem_union_left _ (crit_mem_opairs.2 ⟨h1, hab⟩))
    by_cases h2 : a ∈ B ∧ b ∈ B
    · exact mem_union_left _ (mem_union_right _ (crit_mem_opairs.2 ⟨h2, hab⟩))
    refine mem_union_right _ ?_
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    rcases mem_union.1 (hX ▸ ha : a ∈ A ∪ B) with ha | ha <;>
    rcases mem_union.1 (hX ▸ hb : b ∈ A ∪ B) with hb | hb
    · exact (h1 ⟨ha, hb⟩).elim
    · exact Or.inl (h a (mem_sdiff.2 ⟨ha, fun h' => h2 ⟨h', hb⟩⟩) b (mem_sdiff.2 ⟨hb, fun h' => h1 ⟨ha, h'⟩⟩) hab)
    · exact Or.inr (h b (mem_sdiff.2 ⟨hb, fun h' => h2 ⟨ha, h'⟩⟩) a (mem_sdiff.2 ⟨ha, fun h' => h1 ⟨h', hb⟩⟩)
        hab.symm).symm
    · exact (h2 ⟨ha, hb⟩).elim
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  exact add_le_add (card_union_le _ _) card_le_two

theorem crit_main (n : ℕ) : ∀ (Q M : SimpleGraph V) (X : Finset V), X.card ≤ n → X.Nonempty → Critical Q M X →
    ((opairs M X).card : ℤ) + 4 ≤ 2 * pot (blocks Q X) X := by
  induction n with
  | zero => intro Q M X hn hX; exact absurd (card_pos.2 hX) (by omega)
  | succ n ih =>
  intro Q M X hn hX hc
  by_cases hM : ∀ u ∈ X, ∀ v ∈ X, ¬ M.Adj u v
  · have hop : opairs M X = ∅ := by
      refine eq_empty_of_forall_notMem fun e he => ?_
      obtain ⟨⟨h1, h2⟩, h3⟩ := crit_mem_opairs.1 he
      exact hM _ h1 _ h2 h3
    have := two_le_pot (blocks_forest Q X) hX
    rw [hop, card_empty]; push_cast; linarith
  push Not at hM
  obtain ⟨u, hu, v, hv, huv⟩ := hM
  have hX2 : 2 ≤ X.card := by
    rw [← card_pair huv.ne]; exact card_le_card (insert_subset hu (singleton_subset_iff.2 hv))
  by_cases hG : Good (Q ⊔ M) X
  · -- remove the edge `uv`
    have hng := hc u hu v hv huv X subset_rfl hu hv
    have hcut : ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B ⊆ X ∧ (X \ (A ∪ B)).card ≤ 1 ∧
        ∀ a ∈ A, ∀ b ∈ B, ¬ (Q ⊔ M.deleteEdges {s(u, v)}).Adj a b := by
      by_contra hcon
      push Not at hcon
      exact hng ⟨hX2, hcon⟩
    obtain ⟨A, B, hA, hB, hd, hs, hcard, hno⟩ := hcut
    obtain ⟨x, hx, y, hy, hxy⟩ := hG.2 A B hA hB hd hs hcard
    have hdis := disjoint_left.1 hd
    have hsuv : ∀ a ∈ A, ∀ b ∈ B, (Q ⊔ M).Adj a b → s(a, b) = s(u, v) := by
      intro a ha b hb hab
      by_contra hne
      refine hno a ha b hb ?_
      rcases hab with hab | hab
      · exact Or.inl hab
      · exact Or.inr ((SimpleGraph.deleteEdges_adj ..).2 ⟨hab, hne⟩)
    have honly : ∀ a ∈ A, ∀ b ∈ B, (Q ⊔ M).Adj a b → a = x ∧ b = y := by
      intro a ha b hb hab
      have := (hsuv a ha b hb hab).trans (hsuv x hx y hy hxy).symm
      rcases Sym2.eq_iff.1 this with h | h
      · exact h
      · exact (hdis ha (h.1 ▸ hy)).elim
    have hQno : ∀ a ∈ A, ∀ b ∈ B, ¬ Q.Adj a b := fun a ha b hb hab => hno a ha b hb (Or.inl hab)
    -- all `M`-edges of `X`, given two sides `A', B'` covering `X`
    have hop : ∀ A' B' : Finset V, X = A' ∪ B' → A' \ B' ⊆ A → B' \ A' ⊆ B →
        (opairs M X).card ≤ (opairs M A').card + (opairs M B').card + 2 := by
      intro A' B' hX' h1 h2
      exact crit_opairs_cover hX' fun a ha b hb hab => honly a (h1 ha) b (h2 hb) (Or.inr hab)
    rcases Nat.lt_or_ge 0 (X \ (A ∪ B)).card with h0 | h0
    · -- leftover vertex `c`
      obtain ⟨c, hcC⟩ := card_eq_one.1 (show (X \ (A ∪ B)).card = 1 by omega)
      have hcX := mem_sdiff.1 (hcC ▸ mem_singleton_self c : c ∈ X \ (A ∪ B))
      have hcA : c ∉ A := fun h => hcX.2 (mem_union_left _ h)
      have hcB : c ∉ B := fun h => hcX.2 (mem_union_right _ h)
      have hXe : X = insert c (A ∪ B) := by
        rw [insert_eq, ← hcC, sdiff_union_of_subset hs]
      have hcutA : CritCut (Q ⊔ M) X A B c x y := ⟨hXe, hd, hcA, hcB, hx, hy, hxy, honly⟩
      have hcardX : X.card = A.card + B.card + 1 := by
        rw [hXe, card_insert_of_notMem (by simpa using ⟨hcA, hcB⟩), card_union_of_disjoint hd]
      have hpA := card_pos.2 hA
      have hpB := card_pos.2 hB
      have bA := crit_side_bound hcutA hG hc fun Q' hQ' => ih Q' M _
        (by rw [card_insert_of_notMem hcA]; omega) (insert_nonempty _ _) hQ'
      have bB := crit_side_bound hcutA.symm hG hc fun Q' hQ' => ih Q' M _
        (by rw [card_insert_of_notMem hcB]; omega) (insert_nonempty _ _) hQ'
      have hXu : X = insert c A ∪ insert c B := by
        rw [hXe]; ext v; simp only [mem_insert, mem_union]; tauto
      have hsA : insert c A \ insert c B ⊆ A := by
        intro v; simp only [mem_sdiff, mem_insert]; tauto
      have hsB : insert c B \ insert c A ⊆ B := by
        intro v; simp only [mem_sdiff, mem_insert]; tauto
      have hint : insert c A ∩ insert c B = {c} := by
        ext v
        have := @hdis v
        simp only [mem_inter, mem_insert, mem_singleton]; tauto
      have hp := crit_pot_union_le' (Q := Q) (fun a ha b hb => hQno a (hsA ha) b (hsB hb)) hint
      rw [← hXu] at hp
      have ho := hop _ _ hXu hsA hsB
      have ho' : ((opairs M X).card : ℤ) ≤ (opairs M (insert c A)).card + (opairs M (insert c B)).card + 2 := by
        exact_mod_cast ho
      linarith
    · -- no leftover vertex
      have hXu : X = A ∪ B := by
        have : X \ (A ∪ B) = ∅ := card_eq_zero.1 (by omega)
        exact subset_antisymm (sdiff_eq_empty_iff_subset.1 this) hs
      have hcardX : X.card = A.card + B.card := by rw [hXu, card_union_of_disjoint hd]
      have hpA := card_pos.2 hA
      have hpB := card_pos.2 hB
      have bA := ih Q M A (by omega) hA (hc.mono (subset_union_left.trans hs))
      have bB := ih Q M B (by omega) hB (hc.mono (subset_union_right.trans hs))
      have hint : (A ∩ B).card = 0 := by rw [disjoint_iff_inter_eq_empty.1 hd, card_empty]
      have hp := crit_pot_union_le (Q := Q)
        (fun a ha b hb => hQno a (sdiff_subset ha) b (sdiff_subset hb)) (by omega)
      rw [hint, ← hXu] at hp
      have ho := hop A B hXu sdiff_subset sdiff_subset
      have ho' : ((opairs M X).card : ℤ) ≤ (opairs M A).card + (opairs M B).card + 2 := by
        exact_mod_cast ho
      push_cast at hp
      linarith
  · -- not good: split without any edge across
    have hcut : ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B ⊆ X ∧ (X \ (A ∪ B)).card ≤ 1 ∧
        ∀ a ∈ A, ∀ b ∈ B, ¬ (Q ⊔ M).Adj a b := by
      by_contra hcon
      push Not at hcon
      exact hG ⟨hX2, hcon⟩
    obtain ⟨A, B, hA, hB, hd, hs, hcard, hno⟩ := hcut
    have hdis := disjoint_left.1 hd
    set C := X \ (A ∪ B) with hC
    have hAX : A ⊆ X := subset_union_left.trans hs
    have hBX : B ⊆ X := subset_union_right.trans hs
    have hCX : C ⊆ X := sdiff_subset
    have hXu : X = (A ∪ C) ∪ (B ∪ C) := by
      ext v
      have := @hAX v
      have := @hBX v
      simp only [hC, mem_union, mem_sdiff]; tauto
    have hint : (A ∪ C) ∩ (B ∪ C) = C := by
      ext v
      have := @hdis v
      simp only [mem_union, mem_inter]; tauto
    have hsA : (A ∪ C) \ (B ∪ C) ⊆ A := by
      intro v; simp only [mem_sdiff, mem_union]; tauto
    have hsB : (B ∪ C) \ (A ∪ C) ⊆ B := by
      intro v; simp only [mem_sdiff, mem_union]; tauto
    have hlt : ∀ D E : Finset V, D ⊆ X → E ⊆ X → E.Nonempty → Disjoint D E → E ∩ C = ∅ → (D ∪ C).card ≤ n := by
      intro D E hD hE hEn hDE hEC
      have h1 : D ∪ C ⊆ X \ E := by
        intro v hv
        refine mem_sdiff.2 ⟨union_subset hD hCX hv, fun hvE => ?_⟩
        rcases mem_union.1 hv with h | h
        · exact disjoint_left.1 hDE h hvE
        · exact absurd (hEC ▸ mem_inter.2 ⟨hvE, h⟩) (notMem_empty _)
      have := card_le_card h1
      rw [card_sdiff_of_subset hE] at this
      have := card_pos.2 hEn
      omega
    have hAC : A ∩ C = ∅ := by
      ext v; simp only [hC, mem_inter, mem_sdiff, mem_union, notMem_empty]; tauto
    have hBC : B ∩ C = ∅ := by
      ext v; simp only [hC, mem_inter, mem_sdiff, mem_union, notMem_empty]; tauto
    have bA := ih Q M (A ∪ C) (hlt A B hAX hBX hB hd hBC) (hA.mono subset_union_left)
      (hc.mono (union_subset hAX hCX))
    have bB := ih Q M (B ∪ C) (hlt B A hBX hAX hA hd.symm hAC) (hB.mono subset_union_left)
      (hc.mono (union_subset hBX hCX))
    have hp := crit_pot_union_le (Q := Q)
      (fun a ha b hb hab => hno a (hsA ha) b (hsB hb) (Or.inl hab)) (by rw [hint]; exact hcard)
    rw [hint, ← hXu] at hp
    have ho : (opairs M X).card ≤ (opairs M (A ∪ C)).card + (opairs M (B ∪ C)).card := by
      refine (card_le_card ?_).trans (card_union_le _ _)
      rintro ⟨a, b⟩ he
      obtain ⟨⟨ha, hb⟩, hab⟩ := crit_mem_opairs.1 he
      by_cases h1 : a ∈ A ∪ C ∧ b ∈ A ∪ C
      · exact mem_union_left _ (crit_mem_opairs.2 ⟨h1, hab⟩)
      by_cases h2 : a ∈ B ∪ C ∧ b ∈ B ∪ C
      · exact mem_union_right _ (crit_mem_opairs.2 ⟨h2, hab⟩)
      exfalso
      rcases mem_union.1 (hXu ▸ ha : a ∈ (A ∪ C) ∪ (B ∪ C)) with ha | ha <;>
      rcases mem_union.1 (hXu ▸ hb : b ∈ (A ∪ C) ∪ (B ∪ C)) with hb | hb
      · exact h1 ⟨ha, hb⟩
      · exact hno a (hsA (mem_sdiff.2 ⟨ha, fun h' => h2 ⟨h', hb⟩⟩)) b
          (hsB (mem_sdiff.2 ⟨hb, fun h' => h1 ⟨ha, h'⟩⟩)) (Or.inr hab)
      · exact hno b (hsA (mem_sdiff.2 ⟨hb, fun h' => h2 ⟨ha, h'⟩⟩)) a
          (hsB (mem_sdiff.2 ⟨ha, fun h' => h1 ⟨h', hb⟩⟩)) (Or.inr hab.symm)
      · exact h2 ⟨ha, hb⟩
    have ho' : ((opairs M X).card : ℤ) ≤ (opairs M (A ∪ C)).card + (opairs M (B ∪ C)).card := by
      exact_mod_cast ho
    have hcard' : (C.card : ℤ) ≤ 1 := by exact_mod_cast hcard
    linarith

/-- **Lemma C.** A critical set `M` over `Q` on a nonempty set `X` has at most `trees + pieces - 2` edges
(`opairs` counts every edge twice). -/
theorem critical_bound (Q M : SimpleGraph V) {X : Finset V} (hX : X.Nonempty) (hc : Critical Q M X) :
    ((opairs M X).card : ℤ) + 4 ≤ 2 * pot (blocks Q X) X :=
  crit_main X.card Q M X le_rfl hX hc

/-! ### Lemma C' -/

theorem crit_blocks_erase {Q : SimpleGraph V} {X : Finset V} {x : V} (hx : x ∈ iso (blocks Q X) X) :
    blocks Q (X.erase x) = blocks Q X := by
  have hx' := crit_mem_iso.1 hx
  have hsub : ∀ Z ⊆ X, Good Q Z → Z ⊆ X.erase x := by
    intro Z hZ hg z hz
    refine mem_erase.2 ⟨fun h => ?_, hZ hz⟩
    obtain ⟨D, hD, hZD⟩ := exists_block hZ hg
    exact hx'.2 D hD (hZD (h ▸ hz))
  ext D
  rw [mem_blocks, mem_blocks]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1.trans (erase_subset _ _), h2, fun Z hZ hg => h3 Z (hsub Z hZ hg) hg⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨hsub D h1 h2, h2, fun Z hZ hg => h3 Z (hZ.trans (erase_subset _ _)) hg⟩

theorem crit_iso_erase {Q : SimpleGraph V} {X : Finset V} {x : V} (hx : x ∈ iso (blocks Q X) X) :
    iso (blocks Q (X.erase x)) (X.erase x) = (iso (blocks Q X) X).erase x := by
  ext v
  rw [crit_mem_iso, mem_erase, mem_erase, crit_mem_iso, crit_blocks_erase hx]
  tauto

theorem crit_opairs_erase {M : SimpleGraph V} {X : Finset V} {x : V} :
    (opairs M X).card ≤ (opairs M (X.erase x)).card + 2 * degIn M X x := by
  classical
  have hsub : opairs M X ⊆ (opairs M (X.erase x) ∪ (X.filter fun y => M.Adj x y).image fun y => (x, y))
      ∪ (X.filter fun y => M.Adj x y).image fun y => (y, x) := by
    rintro ⟨a, b⟩ he
    obtain ⟨⟨ha, hb⟩, hab⟩ := crit_mem_opairs.1 he
    simp only at ha hb hab
    rw [mem_union, mem_union]
    by_cases hax : a = x
    · subst hax
      exact Or.inl (Or.inr (mem_image.2 ⟨b, mem_filter.2 ⟨hb, hab⟩, rfl⟩))
    by_cases hbx : b = x
    · subst hbx
      exact Or.inr (mem_image.2 ⟨a, mem_filter.2 ⟨ha, hab.symm⟩, rfl⟩)
    · exact Or.inl (Or.inl (crit_mem_opairs.2 ⟨⟨mem_erase.2 ⟨hax, ha⟩, mem_erase.2 ⟨hbx, hb⟩⟩, hab⟩))
  have h1 := card_le_card hsub
  have h2 := card_union_le (opairs M (X.erase x) ∪ (X.filter fun y => M.Adj x y).image fun y => (x, y))
    ((X.filter fun y => M.Adj x y).image fun y => (y, x))
  have h3 := card_union_le (opairs M (X.erase x)) ((X.filter fun y => M.Adj x y).image fun y => (x, y))
  have h4 := card_image_le (s := X.filter fun y => M.Adj x y) (f := fun y => (x, y))
  have h5 := card_image_le (s := X.filter fun y => M.Adj x y) (f := fun y => (y, x))
  have h6 : degIn M X x = (X.filter fun y => M.Adj x y).card := by unfold degIn; congr
  omega

theorem crit_degIn_mono {M : SimpleGraph V} {X Y : Finset V} (h : Y ⊆ X) (z : V) : degIn M Y z ≤ degIn M X z := by
  classical
  unfold degIn
  exact card_le_card (filter_subset_filter _ h)

theorem crit_main' (n : ℕ) : ∀ (Q M : SimpleGraph V) (X : Finset V), X.card ≤ n → Critical Q M X →
    ((opairs M X).card : ℤ) + 2 * ∑ x ∈ iso (blocks Q X) X, ((2 - degIn M X x : ℕ) : ℤ)
      ≤ 2 * pot (blocks Q X) X := by
  induction n with
  | zero =>
    intro Q M X hn _
    have hX : X = ∅ := card_eq_zero.1 (by omega)
    subst hX
    have hb : blocks Q (∅ : Finset V) = ∅ := by
      refine eq_empty_of_forall_notMem fun D hD => ?_
      have hDm := mem_blocks.1 hD
      have := card_le_card hDm.1
      have := hDm.2.1.1
      rw [card_empty] at *
      omega
    have hi : iso (blocks Q (∅ : Finset V)) ∅ = ∅ := eq_empty_of_forall_notMem fun v hv =>
      notMem_empty _ (crit_mem_iso.1 hv).1
    have ho : opairs M (∅ : Finset V) = ∅ := eq_empty_of_forall_notMem fun v hv =>
      notMem_empty _ (crit_mem_opairs.1 hv).1.1
    rw [crit_pot, hi, ho, hb]
    simp
  | succ n ih =>
    intro Q M X hn hc
    by_cases h : ∃ x ∈ iso (blocks Q X) X, degIn M X x ≤ 1
    · obtain ⟨x, hx, hdeg⟩ := h
      have hxX := (crit_mem_iso.1 hx).1
      have hcard := card_erase_add_one hxX
      have h1 := ih Q M (X.erase x) (by omega) (hc.mono (erase_subset _ _))
      have h2 := crit_opairs_erase (M := M) (X := X) (x := x)
      have hpot : pot (blocks Q (X.erase x)) (X.erase x) + 2 = pot (blocks Q X) X := by
        have hc2 := card_erase_add_one hx
        rw [crit_pot, crit_pot, crit_iso_erase hx, crit_blocks_erase hx]
        rw [← hcard, ← hc2]
        push_cast
        ring
      rw [crit_iso_erase hx] at h1
      have h3 : ∑ z ∈ (iso (blocks Q X) X).erase x, ((2 - degIn M X z : ℕ) : ℤ)
          ≤ ∑ z ∈ (iso (blocks Q X) X).erase x, ((2 - degIn M (X.erase x) z : ℕ) : ℤ) := by
        refine sum_le_sum fun z _ => ?_
        have := crit_degIn_mono (M := M) (erase_subset x X) z
        exact_mod_cast (by omega : 2 - degIn M X z ≤ 2 - degIn M (X.erase x) z)
      rw [← add_sum_erase _ _ hx]
      omega
    · push Not at h
      have h0 : ∑ x ∈ iso (blocks Q X) X, ((2 - degIn M X x : ℕ) : ℤ) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        have := h x hx
        exact_mod_cast (by omega : 2 - degIn M X x = 0)
      rcases X.eq_empty_or_nonempty with hX | hX
      · exact ih Q M X (by rw [hX, card_empty]; omega) hc
      · have := critical_bound Q M hX hc
        rw [h0]
        linarith

/-- **Lemma C'.** With the deficits `2 - deg` of the vertices isolated in `Q` taken into account. -/
theorem critical_bound' (Q M : SimpleGraph V) (X : Finset V) (hc : Critical Q M X) :
    ((opairs M X).card : ℤ) + 2 * ∑ x ∈ iso (blocks Q X) X, ((2 - degIn M X x : ℕ) : ℤ) ≤ 2 * pot (blocks Q X) X :=
  crit_main' X.card Q M X le_rfl hc

end Packing
