import HighConn.Defs

/-! # Lemma K: critical edges relative to pieces -/

set_option linter.unusedSectionVars false

open Finset Packing

namespace HighConn

variable {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ}

/-- Cut inequality: in a `c`-connected set `X`, for `A ⊆ X` nonempty and `W ⊆ X` disjoint from `A` with `A ∪ W ≠ X`, the number of edges
from `A` to `X \ (A ∪ W)` plus `|W|` is at least `c`. -/
theorem CC.cut {H : SimpleGraph V} [DecidableRel H.Adj] {X A W : Finset V} (hX : CC c H X) (hA : A.Nonempty) (hAX : A ⊆ X) (hWX : W ⊆ X)
    (hAW : Disjoint A W) (hne : (X \ (A ∪ W)).Nonempty) :
    c ≤ ((A ×ˢ (X \ (A ∪ W))).filter fun e => H.Adj e.1 e.2).card + W.card := by
  set B := X \ (A ∪ W) with hB
  have hcard : X.card = A.card + W.card + B.card := by
    rw [← card_union_of_disjoint hAW, hB, card_sdiff_of_subset (union_subset hAX hWX)]
    have := card_le_card (union_subset hAX hWX)
    omega
  by_cases hall : ∀ s ∈ A, ∀ t ∈ B, H.Adj s t
  · have h1 : (A ×ˢ B).filter (fun e => H.Adj e.1 e.2) = A ×ˢ B :=
      filter_true_of_mem fun e he => hall _ (mem_product.1 he).1 _ (mem_product.1 he).2
    rw [h1, card_product]
    have h3 := hX.1
    have h4 := hA.card_pos
    have h5 := hne.card_pos
    have : A.card + B.card ≤ A.card * B.card + 1 := by nlinarith
    omega
  · push Not at hall
    obtain ⟨s0, hs0, t0, ht0, hst⟩ := hall
    have ht0' : t0 ∉ A := fun h => (mem_sdiff.1 ht0).2 (mem_union_left _ h)
    set E := (A ×ˢ B).filter fun e => H.Adj e.1 e.2 with hE
    set f : V × V → V := fun e => if e.1 = s0 then e.2 else e.1 with hf
    have hEc : (E.image f).card ≤ E.card := card_image_le
    have hdis : ∀ x ∈ A, x ∉ B := fun x hx h => (mem_sdiff.1 h).2 (mem_union_left _ hx)
    have hs0' : s0 ∉ E.image f := by
      rw [mem_image]
      rintro ⟨e, he, h⟩
      rw [hE, mem_filter, mem_product] at he
      by_cases h1 : e.1 = s0
      · simp only [hf, h1, ite_true] at h
        exact hdis _ hs0 (h ▸ he.1.2)
      · simp only [hf, h1, ite_false] at h
    have ht0'' : t0 ∉ E.image f := by
      rw [mem_image]
      rintro ⟨e, he, h⟩
      rw [hE, mem_filter, mem_product] at he
      by_cases h1 : e.1 = s0
      · simp only [hf, h1, ite_true] at h
        exact hst (h1 ▸ h ▸ he.2)
      · simp only [hf, h1, ite_false] at h
        exact hdis _ he.1.1 (h ▸ ht0)
    have key := hX.2 (A \ E.image f) (B \ E.image f) ⟨s0, mem_sdiff.2 ⟨hs0, hs0'⟩⟩ ⟨t0, mem_sdiff.2 ⟨ht0, ht0''⟩⟩
      (disjoint_left.2 fun x hx hx' => hdis x (mem_sdiff.1 hx).1 (mem_sdiff.1 hx').1)
      (union_subset (sdiff_subset.trans hAX) (sdiff_subset.trans sdiff_subset)) (by
        intro a ha b hb hab
        rw [mem_sdiff] at ha hb
        have hmem : f (a, b) ∈ E.image f :=
          mem_image_of_mem f (mem_filter.2 ⟨mem_product.2 ⟨ha.1, hb.1⟩, hab⟩)
        by_cases h1 : a = s0
        · simp only [hf, h1, ite_true] at hmem
          exact hb.2 hmem
        · simp only [hf, h1, ite_false] at hmem
          exact ha.2 hmem)
    have hsub : X \ (A \ E.image f ∪ B \ E.image f) ⊆ E.image f ∪ W := by
      intro x hx
      by_cases h1 : x ∈ E.image f
      · exact mem_union_left _ h1
      · by_cases h2 : x ∈ W
        · exact mem_union_right _ h2
        · exfalso
          rw [mem_sdiff, mem_union, mem_sdiff, mem_sdiff, hB, mem_sdiff, mem_union] at hx
          tauto
    have h1 := card_le_card hsub
    have h2 := card_union_le (E.image f) W
    omega

/-! ### Bisets: pairs `(A, C)` with `A ⊆ C ⊆ X`; the wall is `C \ A`, the outside `X \ C`. -/

open Classical in
/-- Ordered pairs of adjacent vertices from `A` to the outside of `C`. -/
noncomputable def lkE (H : SimpleGraph V) (X A C : Finset V) : Finset (V × V) :=
  (A ×ˢ (X \ C)).filter fun e => H.Adj e.1 e.2

/-- The biset function. -/
noncomputable def lkg (H : SimpleGraph V) (X A C : Finset V) : ℕ := (lkE H X A C).card + (C \ A).card

variable {H F : SimpleGraph V} {X A C A' C' : Finset V}

theorem lk_mem_E {a b : V} : (a, b) ∈ lkE H X A C ↔ a ∈ A ∧ (b ∈ X ∧ b ∉ C) ∧ H.Adj a b := by
  simp [lkE, and_assoc]

theorem lk_le_g (hX : CC c H X) (hA : A.Nonempty) (hAC : A ⊆ C) (hCX : C ⊆ X) (hne : (X \ C).Nonempty) : c ≤ lkg H X A C := by
  classical
  have h1 : A ∪ (C \ A) = C := union_sdiff_of_subset hAC
  have := hX.cut (A := A) (W := C \ A) hA (hAC.trans hCX) (sdiff_subset.trans hCX) disjoint_sdiff (by rwa [h1])
  rw [h1] at this
  unfold lkg lkE
  convert this

theorem lk_submod (hAC : A ⊆ C) (hAC' : A' ⊆ C') :
    lkg H X (A ∩ A') (C ∩ C') + lkg H X (A ∪ A') (C ∪ C') ≤ lkg H X A C + lkg H X A' C' := by
  have h1 : (lkE H X (A ∩ A') (C ∩ C') ∪ lkE H X (A ∪ A') (C ∪ C')).card ≤ (lkE H X A C ∪ lkE H X A' C').card := by
    refine card_le_card ?_
    rintro ⟨a, b⟩ h
    simp only [mem_union, lk_mem_E, mem_inter] at h ⊢
    tauto
  have h2 : (lkE H X (A ∩ A') (C ∩ C') ∩ lkE H X (A ∪ A') (C ∪ C')).card ≤ (lkE H X A C ∩ lkE H X A' C').card := by
    refine card_le_card ?_
    rintro ⟨a, b⟩ h
    simp only [mem_union, lk_mem_E, mem_inter] at h ⊢
    tauto
  have h3 := card_union_add_card_inter (lkE H X (A ∩ A') (C ∩ C')) (lkE H X (A ∪ A') (C ∪ C'))
  have h4 := card_union_add_card_inter (lkE H X A C) (lkE H X A' C')
  have h5 := card_union_add_card_inter A A'
  have h6 := card_union_add_card_inter C C'
  unfold lkg
  rw [card_sdiff_of_subset hAC, card_sdiff_of_subset hAC', card_sdiff_of_subset (inter_subset_inter hAC hAC'),
    card_sdiff_of_subset (union_subset_union hAC hAC')]
  have h7 := card_le_card hAC
  have h8 := card_le_card hAC'
  have h9 := card_le_card (inter_subset_inter hAC hAC')
  have h10 := card_le_card (union_subset_union hAC hAC')
  omega

/-- Moving a vertex `v` with two crossing edges into the wall lowers `g`. So a biset with `g ≤ c` has no such `v`, unless `A = {v}`. -/
theorem lk_two (hX : CC c H X) (hAC : A ⊆ C) (hCX : C ⊆ X) (hg : lkg H X A C ≤ c) {v u u' : V} (huu : u ≠ u')
    (h : (v, u) ∈ lkE H X A C) (h' : (v, u') ∈ lkE H X A C) (hne : (A.erase v).Nonempty) : False := by
  have hv := (lk_mem_E.1 h).1
  have hu := (lk_mem_E.1 h).2.1
  have h1 := lk_le_g hX hne ((erase_subset _ _).trans hAC) hCX ⟨u, mem_sdiff.2 hu⟩
  have h2 : lkE H X (A.erase v) C ⊆ ((lkE H X A C).erase (v, u)).erase (v, u') := by
    rintro ⟨a, b⟩ hab
    rw [lk_mem_E, mem_erase] at hab
    refine mem_erase.2 ⟨fun hh => hab.1.1 (Prod.ext_iff.1 hh).1, mem_erase.2 ⟨fun hh => hab.1.1 (Prod.ext_iff.1 hh).1, ?_⟩⟩
    exact lk_mem_E.2 ⟨hab.1.2, hab.2⟩
  have h3 := card_le_card h2
  have h4 : (v, u') ∈ (lkE H X A C).erase (v, u) := mem_erase.2 ⟨fun hh => huu (Prod.ext_iff.1 hh).2.symm, h'⟩
  rw [card_erase_of_mem h4, card_erase_of_mem h] at h3
  have h5 := card_pos.2 ⟨_, h4⟩
  rw [card_erase_of_mem h] at h5
  have h6 : (C \ A.erase v).card = (C \ A).card + 1 := by
    rw [card_sdiff_of_subset hAC, card_sdiff_of_subset ((erase_subset _ _).trans hAC), card_erase_of_mem hv]
    have := card_le_card hAC
    have := card_pos.2 ⟨v, hv⟩
    omega
  unfold lkg at h1 hg
  omega

/-- `(A, C)` separates `u` from `v`, the wall has `c - 1` vertices and `uv` is the only crossing edge. -/
structure LkT (c : ℕ) (H : SimpleGraph V) (X : Finset V) (u v : V) (A C : Finset V) : Prop where
  sub : A ⊆ C
  subX : C ⊆ X
  left : u ∈ A
  right : v ∈ X
  right' : v ∉ C
  wall : (C \ A).card + 1 = c
  adj : H.Adj u v
  only : ∀ a ∈ A, ∀ b ∈ X, b ∉ C → H.Adj a b → a = u ∧ b = v

theorem LkT.symm {u v : V} (h : LkT c H X u v A C) : LkT c H X v u (X \ C) (X \ A) where
  sub := sdiff_subset_sdiff Subset.rfl h.sub
  subX := sdiff_subset
  left := mem_sdiff.2 ⟨h.right, h.right'⟩
  right := h.subX (h.sub h.left)
  right' := fun hh => (mem_sdiff.1 hh).2 h.left
  wall := by
    have : (X \ A) \ (X \ C) = C \ A := by
      ext x
      have := @h.subX x
      simp only [mem_sdiff]
      tauto
    rw [this, h.wall]
  adj := h.adj.symm
  only := by
    intro a ha b hb hb' hab
    rw [mem_sdiff] at ha
    have hbA : b ∈ A := by
      by_contra hh
      exact hb' (mem_sdiff.2 ⟨hb, hh⟩)
    exact (h.only b hbA a ha.1 ha.2 hab.symm).symm

theorem LkT.mem_E {u v : V} (h : LkT c H X u v A C) : (u, v) ∈ lkE H X A C :=
  lk_mem_E.2 ⟨h.left, ⟨h.right, h.right'⟩, h.adj⟩

theorem LkT.g {u v : V} (h : LkT c H X u v A C) : lkg H X A C = c := by
  have : lkE H X A C = {(u, v)} := by
    ext ⟨a, b⟩
    rw [mem_singleton]
    constructor
    · intro hh
      obtain ⟨h1, h2, h3⟩ := lk_mem_E.1 hh
      obtain ⟨rfl, rfl⟩ := h.only a h1 b h2.1 h2.2 h3
      rfl
    · intro hh
      rw [hh]
      exact h.mem_E
  unfold lkg
  rw [this, card_singleton, add_comm, h.wall]

/-- A critical edge gives a tight biset. -/
theorem lk_exists (hX : CC c H X) {u v : V} (hcrit : ¬ CC c (H.deleteEdges {s(u, v)}) X) : ∃ A C, LkT c H X u v A C := by
  unfold CC at hcrit
  push Not at hcrit
  obtain ⟨A, B, hA, hB, hAB, hABX, hno, hlt⟩ := hcrit hX.1
  have hBX : B ⊆ X := subset_union_right.trans hABX
  have hAX : A ⊆ X := subset_union_left.trans hABX
  have hAC : A ⊆ X \ B := fun x hx => mem_sdiff.2 ⟨hAX hx, disjoint_left.1 hAB hx⟩
  have hwall : (X \ B) \ A = X \ (A ∪ B) := by
    ext x; simp only [mem_sdiff, mem_union]; tauto
  have hout : X \ (X \ B) = B := by exact Finset.sdiff_sdiff_eq_self hBX
  have hg := lk_le_g hX hA hAC sdiff_subset (by rwa [hout])
  have honly : ∀ a ∈ A, ∀ b ∈ B, H.Adj a b → s(a, b) = s(u, v) := by
    intro a ha b hb hab
    by_contra hne
    exact hno a ha b hb ((SimpleGraph.deleteEdges_adj).2 ⟨hab, hne⟩)
  have hmemB : ∀ b, b ∈ X → b ∉ X \ B → b ∈ B := by
    intro b h1 h2
    by_contra h3
    exact h2 (mem_sdiff.2 ⟨h1, h3⟩)
  have hone : (lkE H X A (X \ B)).card ≤ 1 := by
    rw [card_le_one]
    rintro ⟨a, b⟩ h ⟨a', b'⟩ h'
    obtain ⟨h1, h2, h3⟩ := lk_mem_E.1 h
    obtain ⟨h1', h2', h3'⟩ := lk_mem_E.1 h'
    have hb := hmemB b h2.1 h2.2
    have hb' := hmemB b' h2'.1 h2'.2
    have := (honly a h1 b hb h3).trans (honly a' h1' b' hb' h3').symm
    rcases Sym2.eq_iff.1 this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hb' (disjoint_left.1 hAB h1)
  unfold lkg at hg
  rw [hwall] at hg
  obtain ⟨⟨a, b⟩, hab⟩ : (lkE H X A (X \ B)).Nonempty := by
    rw [← card_pos]; omega
  obtain ⟨h1, h2, h3⟩ := lk_mem_E.1 hab
  have hT : LkT c H X a b A (X \ B) :=
    { sub := hAC, subX := sdiff_subset, left := h1, right := h2.1, right' := h2.2
      wall := by rw [hwall]; omega
      adj := h3
      only := by
        intro a' ha' b' hb' hb'' hab'
        have := card_le_one.1 hone _ (lk_mem_E.2 ⟨ha', ⟨hb', hb''⟩, hab'⟩) _ hab
        exact Prod.ext_iff.1 this }
  rcases Sym2.eq_iff.1 (honly a h1 b (hmemB b h2.1 h2.2) h3) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, _, hT⟩
  · exact ⟨_, _, hT.symm⟩

/-! ### Pieces -/

/-- A piece meeting `A` lies in `C`. -/
theorem lk_piece {u v : V} (h : LkT c H X u v A C) {D : Finset V} (hDX : D ⊆ X) (hD : CC c H D) (huv : ¬ (u ∈ D ∧ v ∈ D))
    {x : V} (hx : x ∈ D) (hxA : x ∈ A) : D ⊆ C := by
  intro y hy
  by_contra hyC
  have hAC := h.sub
  have := hD.2 (D ∩ A) (D \ C) ⟨x, mem_inter.2 ⟨hx, hxA⟩⟩ ⟨y, mem_sdiff.2 ⟨hy, hyC⟩⟩
    (disjoint_left.2 fun z hz hz' => (mem_sdiff.1 hz').2 (hAC (mem_inter.1 hz).2))
    (union_subset inter_subset_left sdiff_subset) (by
      intro a ha b hb hab
      rw [mem_inter] at ha
      rw [mem_sdiff] at hb
      obtain ⟨rfl, rfl⟩ := h.only a ha.2 b (hDX hb.1) hb.2 hab
      exact huv ⟨ha.1, hb.1⟩)
  have h2 : D \ (D ∩ A ∪ D \ C) ⊆ C \ A := by
    intro z hz
    simp only [mem_sdiff, mem_union, mem_inter] at hz ⊢
    tauto
  have := card_le_card h2
  have := h.wall
  omega

/-- Intersection of a family of tight bisets whose heads lie in `P`. `D1` avoids all the sides `A`. -/
theorem lk_inter (hX : CC c H X) {D1 P : Finset V} (hD1X : D1 ⊆ X) (hD1 : 2 * c ≤ D1.card)
    (α β : V × V → Finset V) (hP : P.card = 1 ∨ 2 * c ≤ P.card) :
    ∀ T : Finset (V × V), T.Nonempty →
    (∀ e ∈ T, LkT c H X e.1 e.2 (α e) (β e) ∧ Disjoint D1 (α e) ∧ e.1 ∈ P ∧ P ⊆ β e) →
    ∃ A C, A ⊆ C ∧ C ⊆ X ∧ Disjoint D1 A ∧ P ⊆ C ∧ lkg H X A C = c ∧ (∀ e ∈ T, C ⊆ β e) ∧ (∀ x, (∀ e ∈ T, x ∈ α e) → x ∈ A) := by
  intro T hT
  induction hT using Finset.Nonempty.cons_induction with
  | singleton e =>
    intro h
    obtain ⟨h1, h2, h3, h4⟩ := h e (mem_singleton_self e)
    exact ⟨α e, β e, h1.sub, h1.subX, h2, h4, h1.g, by simp, by simp⟩
  | cons e T he hT ih =>
    intro h
    obtain ⟨A, C, hAC, hCX, hDA, hPC, hg, hC, hA⟩ := ih fun f hf => h f (mem_cons_of_mem hf)
    obtain ⟨h1, h2, h3, h4⟩ := h e (mem_cons_self e T)
    have hw := h1.wall
    have hw' : (C \ A).card ≤ c := by unfold lkg at hg; omega
    have hne : (A ∩ α e).Nonempty := by
      rcases hP with hP | hP
      · obtain ⟨x, rfl⟩ := card_eq_one.1 hP
        refine ⟨x, mem_inter.2 ⟨hA x fun f hf => ?_, ?_⟩⟩
        · have h5 := h f (mem_cons_of_mem hf)
          have := h5.1.left
          rwa [mem_singleton.1 h5.2.2.1] at this
        · have := h1.left
          rwa [mem_singleton.1 h3] at this
      · by_contra hh
        rw [not_nonempty_iff_eq_empty] at hh
        have : P ⊆ (C \ A) ∪ (β e \ α e) := by
          intro x hx
          have h6 := hPC hx
          have h7 := h4 hx
          have h8 : x ∉ A ∩ α e := by rw [hh]; exact notMem_empty x
          rw [mem_inter] at h8
          simp only [mem_union, mem_sdiff]
          tauto
        have := card_le_card this
        have := card_union_le (C \ A) (β e \ α e)
        omega
    have hne' : (X \ (C ∪ β e)).Nonempty := by
      by_contra hh
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hh
      have : D1 ⊆ (C \ A) ∪ (β e \ α e) := by
        intro x hx
        have h6 := hh (hD1X hx)
        have h7 := disjoint_left.1 hDA hx
        have h8 := disjoint_left.1 h2 hx
        simp only [mem_union, mem_sdiff] at h6 ⊢
        tauto
      have := card_le_card this
      have := card_union_le (C \ A) (β e \ α e)
      omega
    have s0 := lk_submod (H := H) (X := X) hAC h1.sub
    have s1 := lk_le_g hX hne (inter_subset_inter hAC h1.sub) (inter_subset_left.trans hCX) (by
      obtain ⟨x, hx⟩ := hne'
      refine ⟨x, ?_⟩
      simp only [mem_sdiff, mem_union, mem_inter] at hx ⊢
      tauto)
    have s2 := lk_le_g hX (A := A ∪ α e) (hne.mono (inter_subset_left.trans subset_union_left)) (union_subset_union hAC h1.sub)
      (union_subset hCX h1.subX) hne'
    have s3 := h1.g
    refine ⟨A ∩ α e, C ∩ β e, inter_subset_inter hAC h1.sub, inter_subset_left.trans hCX, hDA.mono_right inter_subset_left,
      subset_inter hPC h4, by omega, ?_, ?_⟩
    · intro f hf
      rcases mem_cons.1 hf with rfl | hf
      · exact inter_subset_right
      · exact inter_subset_left.trans (hC f hf)
    · intro x hx
      exact mem_inter.2 ⟨hA x fun f hf => hx f (mem_cons_of_mem hf), hx e (mem_cons_self e T)⟩

/-- At most `c` tight pairs have their head in `P`. -/
theorem lk_heads (hX : CC c H X) {D1 P : Finset V} (hD1X : D1 ⊆ X) (hD1 : 2 * c ≤ D1.card)
    (α β : V × V → Finset V) (hP : P.card = 1 ∨ 2 * c ≤ P.card) (T : Finset (V × V))
    (h : ∀ e ∈ T, LkT c H X e.1 e.2 (α e) (β e) ∧ Disjoint D1 (α e) ∧ e.1 ∈ P ∧ P ⊆ β e) : T.card ≤ c := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  obtain ⟨A, C, hAC, hCX, hDA, hPC, hg, hC, hA⟩ := lk_inter hX hD1X hD1 α β hP T hT h
  have h1 : (T.filter fun e => e.1 ∈ A).card ≤ (lkE H X A C).card := by
    refine card_le_card ?_
    rintro ⟨a, b⟩ he
    obtain ⟨he, ha⟩ := mem_filter.1 he
    have h5 := (h _ he).1
    exact lk_mem_E.2 ⟨ha, ⟨h5.right, fun hh => h5.right' (hC _ he hh)⟩, h5.adj⟩
  have h2 : (T.filter fun e => ¬ e.1 ∈ A).card ≤ (C \ A).card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro e he
      obtain ⟨he, ha⟩ := mem_filter.1 (mem_coe.1 he)
      exact mem_coe.2 (mem_sdiff.2 ⟨hPC (h e he).2.2.1, ha⟩)
    · rintro ⟨v, u⟩ he ⟨v', u'⟩ he' hvv
      obtain ⟨he, ha⟩ := mem_filter.1 (mem_coe.1 he)
      obtain ⟨he', ha'⟩ := mem_filter.1 (mem_coe.1 he')
      dsimp only at hvv
      subst hvv
      by_contra hne
      have huu : u ≠ u' := fun hh => hne (by rw [hh])
      rcases hP with hP | hP
      · obtain ⟨x, rfl⟩ := card_eq_one.1 hP
        have hvx := mem_singleton.1 (h _ he).2.2.1
        dsimp only at hvx ha
        refine ha (hA v fun f hf => ?_)
        have h5 := h f hf
        have := h5.1.left
        rwa [mem_singleton.1 h5.2.2.1, ← hvx] at this
      · obtain ⟨A2, C2, kAC, kCX, -, kPC, kg, kC, kA⟩ := lk_inter hX hD1X hD1 α β (P := P) (Or.inr hP) {(v, u), (v, u')} (by simp) (by
          intro e hee
          rw [mem_insert, mem_singleton] at hee
          rcases hee with rfl | rfl
          · exact h _ he
          · exact h _ he')
        have t1 := (h _ he).1
        have t2 := (h _ he').1
        have hv : v ∈ A2 := kA v (by
          intro e hee
          rw [mem_insert, mem_singleton] at hee
          rcases hee with rfl | rfl
          · exact t1.left
          · exact t2.left)
        have m1 : (v, u) ∈ lkE H X A2 C2 :=
          lk_mem_E.2 ⟨hv, ⟨t1.right, fun hh => t1.right' (kC _ (by simp) hh)⟩, t1.adj⟩
        have m2 : (v, u') ∈ lkE H X A2 C2 :=
          lk_mem_E.2 ⟨hv, ⟨t2.right, fun hh => t2.right' (kC _ (by simp) hh)⟩, t2.adj⟩
        refine lk_two hX kAC kCX kg.le huu m1 m2 ?_
        rw [← card_pos, card_erase_of_mem hv]
        have hh : ({(v, u), (v, u')} : Finset (V × V)) ⊆ lkE H X A2 C2 := by
          intro e hee
          rw [mem_insert, mem_singleton] at hee
          rcases hee with rfl | rfl <;> assumption
        have hh1 := card_le_card hh
        rw [card_pair (by simpa using huu)] at hh1
        have hh2 : P ⊆ A2 ∪ (C2 \ A2) := by rw [union_sdiff_of_subset kAC]; exact kPC
        have hh3 := card_le_card hh2
        have hh4 := card_union_le A2 (C2 \ A2)
        unfold lkg at kg
        omega
  have h3 := card_filter_add_card_filter_not (s := T) (fun e => e.1 ∈ A)
  unfold lkg at hg
  omega

open Classical in
/-- Lemma K when there is a piece. -/
theorem lk_pieces (hH : CC c H X) (𝓓 : Finset (Finset V)) (hne : 𝓓.Nonempty)
    (h𝓓 : ∀ D ∈ 𝓓, D ⊆ X ∧ 2 * c ≤ D.card ∧ CC c H D)
    (hout : ∀ u ∈ X, ∀ v ∈ X, F.Adj u v → ∀ D ∈ 𝓓, ¬ (u ∈ D ∧ v ∈ D))
    (hcrit : ∀ u ∈ X, ∀ v ∈ X, F.Adj u v → ¬ CC c (H.deleteEdges {s(u, v)}) X) :
    ((X ×ˢ X).filter fun e => F.Adj e.1 e.2).card ≤ 2 * (c * (𝓓.card + (loose 𝓓 X).card)) := by
  obtain ⟨D1, hD1⟩ := hne
  obtain ⟨hD1X, hD1c, hD1C⟩ := h𝓓 D1 hD1
  set S := (X ×ˢ X).filter fun e => F.Adj e.1 e.2 with hS
  set O := S.filter fun e => ∃ A C, LkT c H X e.1 e.2 A C ∧ Disjoint D1 A with hO
  have hSO : S ⊆ O ∪ O.image Prod.swap := by
    rintro ⟨u, v⟩ he
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    rw [mem_product] at h1
    dsimp only at h1 h2
    obtain ⟨A, C, hT⟩ := lk_exists hH (hcrit u h1.1 v h1.2 h2)
    by_cases hd : Disjoint D1 A
    · exact mem_union_left _ (mem_filter.2 ⟨he, A, C, hT, hd⟩)
    · obtain ⟨x, hx, hxA⟩ := not_disjoint_iff.1 hd
      have := lk_piece hT hD1X hD1C (hout u h1.1 v h1.2 h2 D1 hD1) hx hxA
      refine mem_union_right _ (mem_image.2 ⟨(v, u), mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨h1.2, h1.1⟩, h2.symm⟩,
        X \ C, X \ A, hT.symm, ?_⟩, rfl⟩)
      exact disjoint_left.2 fun y hy hy' => (mem_sdiff.1 hy').2 (this hy)
  have hS2 : S.card ≤ 2 * O.card := by
    have h1 := card_le_card hSO
    have h2 := card_union_le O (O.image Prod.swap)
    have h3 : (O.image Prod.swap).card ≤ O.card := card_image_le
    omega
  have hch : ∀ e : V × V, ∃ p : Finset V × Finset V, e ∈ O → LkT c H X e.1 e.2 p.1 p.2 ∧ Disjoint D1 p.1 := by
    intro e
    by_cases he : e ∈ O
    · obtain ⟨A, C, h⟩ := (mem_filter.1 he).2
      exact ⟨(A, C), fun _ => h⟩
    · exact ⟨(∅, ∅), fun h => absurd h he⟩
  choose p hp using hch
  have hOX : ∀ e ∈ O, e.1 ∈ X ∧ e.2 ∈ X ∧ F.Adj e.1 e.2 := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_filter.1 he).1
    rw [mem_product] at h1
    exact ⟨h1.1, h1.2, h2⟩
  set 𝓟 := 𝓓 ∪ (loose 𝓓 X).image fun x => ({x} : Finset V) with h𝓟
  have hcov : O ⊆ 𝓟.biUnion fun P => O.filter fun e => e.1 ∈ P := by
    intro e he
    rw [mem_biUnion]
    by_cases hD : ∃ D ∈ 𝓓, e.1 ∈ D
    · obtain ⟨D, hD, heD⟩ := hD
      exact ⟨D, mem_union_left _ hD, mem_filter.2 ⟨he, heD⟩⟩
    · push Not at hD
      exact ⟨{e.1}, mem_union_right _ (mem_image.2 ⟨e.1, mem_filter.2 ⟨(hOX e he).1, hD⟩, rfl⟩),
        mem_filter.2 ⟨he, mem_singleton_self _⟩⟩
  have hbd : ∀ P ∈ 𝓟, (O.filter fun e => e.1 ∈ P).card ≤ c := by
    intro P hP
    refine lk_heads hH hD1X hD1c (fun e => (p e).1) (fun e => (p e).2) (P := P) ?_ _ ?_
    · rcases mem_union.1 hP with h | h
      · exact Or.inr (h𝓓 P h).2.1
      · obtain ⟨x, -, rfl⟩ := mem_image.1 h
        exact Or.inl (card_singleton x)
    · intro e he
      obtain ⟨he, heP⟩ := mem_filter.1 he
      obtain ⟨h1, h2⟩ := hp e he
      refine ⟨h1, h2, heP, ?_⟩
      rcases mem_union.1 hP with h | h
      · obtain ⟨k1, k2, k3⟩ := hOX e he
        exact lk_piece h1 (h𝓓 P h).1 (h𝓓 P h).2.2 (hout _ k1 _ k2 k3 P h) heP h1.left
      · obtain ⟨x, -, rfl⟩ := mem_image.1 h
        rw [singleton_subset_iff, ← mem_singleton.1 heP]
        exact h1.sub h1.left
  have h1 := (card_le_card hcov).trans (card_biUnion_le_card_mul _ _ c hbd)
  have h2 : 𝓟.card ≤ 𝓓.card + (loose 𝓓 X).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have h3 := Nat.mul_le_mul_right c h2
  rw [mul_comm c]
  omega

/-! ### No pieces: Mader's theorem -/

open Classical in
/-- Neighbours in `X`. -/
noncomputable def lkN (H : SimpleGraph V) (X : Finset V) (v : V) : Finset V := X.filter fun w => H.Adj v w

/-- A biset with `g ≤ c` and two crossing edges at `y` forces `deg y ≤ c`. -/
theorem lk_deg (hX : CC c H X) (hAC : A ⊆ C) (hCX : C ⊆ X) (hg : lkg H X A C ≤ c) {v u u' : V} (huu : u ≠ u')
    (h : (v, u) ∈ lkE H X A C) (h' : (v, u') ∈ lkE H X A C) : (lkN H X v).card ≤ c := by
  classical
  have hv := (lk_mem_E.1 h).1
  by_cases hne : (A.erase v).Nonempty
  · exact (lk_two hX hAC hCX hg huu h h' hne).elim
  have hA : A ⊆ {v} := by
    intro x hx
    by_contra hh
    exact hne ⟨x, mem_erase.2 ⟨fun hxv => hh (mem_singleton.2 hxv), hx⟩⟩
  have hsub : lkN H X v ⊆ (lkE H X A C).image Prod.snd ∪ (C \ A) := by
    intro w hw
    obtain ⟨hwX, hvw⟩ := mem_filter.1 hw
    by_cases hwC : w ∈ C
    · refine mem_union_right _ (mem_sdiff.2 ⟨hwC, fun hwA => ?_⟩)
      exact hvw.ne' (mem_singleton.1 (hA hwA))
    · exact mem_union_left _ (mem_image.2 ⟨(v, w), lk_mem_E.2 ⟨hv, ⟨hwX, hwC⟩, hvw⟩, rfl⟩)
  have h1 := card_le_card hsub
  have h2 := card_union_le ((lkE H X A C).image Prod.snd) (C \ A)
  have h3 : ((lkE H X A C).image Prod.snd).card ≤ (lkE H X A C).card := card_image_le
  unfold lkg at hg
  omega

/-- The uncrossing step in Mader's theorem: `x → y → z` critical edges, `deg y > c`; then the far side of the second is smaller. -/
theorem lk_step (hX : CC c H X) {x y z : V} (hxz : x ≠ z) (hdeg : c < (lkN H X y).card)
    (h : LkT c H X x y A C) (h' : LkT c H X y z A' C') : (X \ C').card < (X \ C).card := by
  have hs := h.symm
  set B := X \ C with hB
  set K := X \ A with hK
  have hBK : B ⊆ K := hs.sub
  have hKX : K ⊆ X := hs.subX
  have hyB : y ∈ B := hs.left
  have hxK : x ∉ K := hs.right'
  have hPQ : B ∩ A' ⊆ K ∩ C' := inter_subset_inter hBK h'.sub
  have hQX : K ∩ C' ⊆ X := inter_subset_left.trans hKX
  have m1 : (y, x) ∈ lkE H X (B ∩ A') (K ∩ C') :=
    lk_mem_E.2 ⟨mem_inter.2 ⟨hyB, h'.left⟩, ⟨hs.right, fun hh => hxK (mem_inter.1 hh).1⟩, hs.adj⟩
  have m2 : (y, z) ∈ lkE H X (B ∩ A') (K ∩ C') :=
    lk_mem_E.2 ⟨mem_inter.2 ⟨hyB, h'.left⟩, ⟨h'.right, fun hh => h'.right' (mem_inter.1 hh).2⟩, h'.adj⟩
  have hg : c < lkg H X (B ∩ A') (K ∩ C') := by
    by_contra hh
    have := lk_deg hX hPQ hQX (not_lt.1 hh) hxz m1 m2
    omega
  have hunion : X ⊆ K ∪ C' := by
    rw [← sdiff_eq_empty_iff_subset, ← not_nonempty_iff_eq_empty]
    intro hne
    have s0 := lk_submod (H := H) (X := X) hBK h'.sub
    have s1 := lk_le_g hX (A := B ∪ A') ⟨y, mem_union_left _ hyB⟩ (union_subset_union hBK h'.sub) (union_subset hKX h'.subX) hne
    have s2 := hs.g
    have s3 := h'.g
    omega
  have hE : (lkE H X (B ∩ A') (K ∩ C')).card ≤ 2 := by
    refine (card_le_card (t := {(y, x), (y, z)}) ?_).trans card_le_two
    rintro ⟨a, b⟩ hab
    obtain ⟨h1, h2, h3⟩ := lk_mem_E.1 hab
    rw [mem_inter] at h1 h2
    rw [mem_insert, mem_singleton]
    by_cases hbK : b ∈ K
    · obtain ⟨rfl, rfl⟩ := h'.only a h1.2 b h2.1 (fun hh => h2.2 ⟨hbK, hh⟩) h3
      exact Or.inr rfl
    · obtain ⟨rfl, rfl⟩ := hs.only a h1.1 b h2.1 hbK h3
      exact Or.inl rfl
  have hw := hs.wall
  have hw' := h'.wall
  -- count: |K ∩ C'| - |B ∩ A'| ≥ c - 1 = |K| - |B| = |C'| - |A'|, and K ∪ C' = X
  have hKC : K ∪ C' = X := Subset.antisymm (union_subset hKX h'.subX) hunion
  have e1 := card_union_add_card_inter K C'
  rw [hKC] at e1
  have e2 := card_sdiff_of_subset hBK
  have e4 := card_sdiff_of_subset hPQ
  have e5 := card_sdiff_of_subset h'.subX
  have e6 := card_le_card hBK
  have e8 := card_le_card hPQ
  have e9 := card_le_card h'.subX
  have e10 := card_pos.2 ⟨y, mem_inter.2 ⟨hyB, h'.left⟩⟩
  unfold lkg at hg
  omega

/-- A graph in which every vertex set `S' ⊆ S` with an edge inside has a vertex with at most one neighbour in `S'` has at most `|S|`
edges inside `S`. -/
theorem lk_forest (F : SimpleGraph V) (S : Finset V)
    (h : ∀ S' ⊆ S, (∃ x ∈ S', ∃ y ∈ S', F.Adj x y) → ∃ v ∈ S', (lkN F S' v).card ≤ 1) : (lkE F S S ∅).card ≤ 2 * S.card := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hne : ∃ x ∈ S, ∃ y ∈ S, F.Adj x y
    · obtain ⟨v, hv, hdeg⟩ := h S Subset.rfl hne
      have h1 := ih (S.erase v) (erase_ssubset hv) fun S' hS' => h S' (hS'.trans (erase_subset _ _))
      have hsub : lkE F S S ∅ ⊆ lkE F (S.erase v) (S.erase v) ∅ ∪
          ((lkN F S v).image (fun w => (v, w)) ∪ (lkN F S v).image (fun w => (w, v))) := by
        rintro ⟨a, b⟩ hab
        obtain ⟨ha, ⟨hb, -⟩, hadj⟩ := lk_mem_E.1 hab
        by_cases hav : a = v
        · subst hav
          exact mem_union_right _ (mem_union_left _ (mem_image.2 ⟨b, mem_filter.2 ⟨hb, hadj⟩, rfl⟩))
        by_cases hbv : b = v
        · subst hbv
          exact mem_union_right _ (mem_union_right _ (mem_image.2 ⟨a, mem_filter.2 ⟨ha, hadj.symm⟩, rfl⟩))
        exact mem_union_left _ (lk_mem_E.2 ⟨mem_erase.2 ⟨hav, ha⟩, ⟨mem_erase.2 ⟨hbv, hb⟩, notMem_empty _⟩, hadj⟩)
      have h2 := card_le_card hsub
      have h3 := card_union_le (lkE F (S.erase v) (S.erase v) ∅)
        ((lkN F S v).image (fun w => (v, w)) ∪ (lkN F S v).image (fun w => (w, v)))
      have h4 := card_union_le ((lkN F S v).image (fun w => (v, w))) ((lkN F S v).image (fun w => (w, v)))
      have h5 : ((lkN F S v).image (fun w => (v, w))).card ≤ (lkN F S v).card := card_image_le
      have h6 : ((lkN F S v).image (fun w => (w, v))).card ≤ (lkN F S v).card := card_image_le
      rw [card_erase_of_mem hv] at h1
      have h7 := card_pos.2 ⟨v, hv⟩
      omega
    · have : lkE F S S ∅ = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro ⟨a, b⟩ hab
        obtain ⟨ha, ⟨hb, -⟩, hadj⟩ := lk_mem_E.1 hab
        exact hne ⟨a, ha, b, hb, hadj⟩
      rw [this]; simp

/-- Mader: critical edges between vertices of degree `> c` contain no subgraph of minimum degree two. -/
theorem lk_mader (hX : CC c H X)
    (hcrit : ∀ u ∈ X, ∀ v ∈ X, F.Adj u v → ¬ CC c (H.deleteEdges {s(u, v)}) X) {S : Finset V} (hSX : S ⊆ X)
    (hS : ∀ y ∈ S, c < (lkN H X y).card) (hne : ∃ x ∈ S, ∃ y ∈ S, F.Adj x y) : ∃ v ∈ S, (lkN F S v).card ≤ 1 := by
  classical
  by_contra hcon
  push Not at hcon
  have key : ∀ n : ℕ, ∀ x ∈ S, ∀ y ∈ S, F.Adj x y → ∀ A C, LkT c H X x y A C → (X \ C).card = n → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx y hy hxy A C hT hn
      obtain ⟨z, hz, hzx⟩ := exists_mem_ne (hcon y hy) x
      obtain ⟨hzS, hyz⟩ := mem_filter.1 hz
      obtain ⟨A', C', hT'⟩ := lk_exists hX (hcrit y (hSX hy) z (hSX hzS) hyz)
      exact ih _ (hn ▸ lk_step hX hzx.symm (hS y hy) hT hT') y hy z hzS hyz A' C' hT' rfl
  obtain ⟨x, hx, y, hy, hxy⟩ := hne
  obtain ⟨A, C, hT⟩ := lk_exists hX (hcrit x (hSX hx) y (hSX hy) hxy)
  exact key _ x hx y hy hxy A C hT rfl

open Classical in
/-- Lemma K without pieces. -/
theorem lk_nopieces (hc : 1 ≤ c) (hH : CC c H X) (hF : F ≤ H)
    (hcrit : ∀ u ∈ X, ∀ v ∈ X, F.Adj u v → ¬ CC c (H.deleteEdges {s(u, v)}) X) :
    ((X ×ˢ X).filter fun e => F.Adj e.1 e.2).card ≤ 2 * (c * X.card) := by
  set L := X.filter fun y => (lkN H X y).card ≤ c with hL
  set S := X.filter fun y => ¬ (lkN H X y).card ≤ c with hSd
  have hLS : L.card + S.card = X.card := card_filter_add_card_filter_not _
  have h1 : (lkE F S S ∅).card ≤ 2 * S.card := by
    refine lk_forest F S fun S' hS' hne => ?_
    exact lk_mader hH hcrit (hS'.trans (filter_subset _ _)) (fun y hy => not_le.1 (mem_filter.1 (hS' hy)).2) hne
  set E1 := L.biUnion fun v => (lkN H X v).image fun w => (v, w) with hE1
  have h2 : E1.card ≤ L.card * c :=
    card_biUnion_le_card_mul _ _ _ fun v hv => card_image_le.trans (mem_filter.1 hv).2
  have h3 : (E1.image Prod.swap).card ≤ E1.card := card_image_le
  have hsub : ((X ×ˢ X).filter fun e => F.Adj e.1 e.2) ⊆ lkE F S S ∅ ∪ (E1 ∪ E1.image Prod.swap) := by
    rintro ⟨a, b⟩ hab
    obtain ⟨hab, hadj⟩ := mem_filter.1 hab
    obtain ⟨ha, hb⟩ := mem_product.1 hab
    dsimp only at ha hb hadj
    by_cases haL : (lkN H X a).card ≤ c
    · refine mem_union_right _ (mem_union_left _ (mem_biUnion.2 ⟨a, mem_filter.2 ⟨ha, haL⟩, ?_⟩))
      exact mem_image.2 ⟨b, mem_filter.2 ⟨hb, hF hadj⟩, rfl⟩
    by_cases hbL : (lkN H X b).card ≤ c
    · refine mem_union_right _ (mem_union_right _ (mem_image.2 ⟨(b, a), mem_biUnion.2 ⟨b, mem_filter.2 ⟨hb, hbL⟩, ?_⟩, rfl⟩))
      exact mem_image.2 ⟨a, mem_filter.2 ⟨ha, (hF hadj).symm⟩, rfl⟩
    exact mem_union_left _ (lk_mem_E.2 ⟨mem_filter.2 ⟨ha, haL⟩, ⟨mem_filter.2 ⟨hb, hbL⟩, notMem_empty _⟩, hadj⟩)
  have h4 := card_le_card hsub
  have h5 := card_union_le (lkE F S S ∅) (E1 ∪ E1.image Prod.swap)
  have h6 := card_union_le E1 (E1.image Prod.swap)
  have h7 : S.card ≤ S.card * c := Nat.le_mul_of_pos_right _ hc
  have h8 : c * X.card = L.card * c + S.card * c := by rw [← hLS]; ring
  omega

open Classical in
/-- **Lemma K.** `H` is `c`-connected on `X`; the pieces `D ∈ 𝓓` are `c`-connected subsets of `X` with at least `2c` vertices; every edge of
`F ≤ H` inside `X` lies in no piece and is critical: `H` minus that edge is not `c`-connected on `X`. Then `F` has at most
`c * (number of pieces + number of vertices of X in no piece)` edges inside `X` (ordered pairs count each edge twice). -/
theorem lemmaK (hc : 1 ≤ c) {H F : SimpleGraph V} {X : Finset V} (hH : CC c H X) (𝓓 : Finset (Finset V))
    (h𝓓 : ∀ D ∈ 𝓓, D ⊆ X ∧ 2 * c ≤ D.card ∧ CC c H D) (hF : F ≤ H)
    (hout : ∀ u ∈ X, ∀ v ∈ X, F.Adj u v → ∀ D ∈ 𝓓, ¬ (u ∈ D ∧ v ∈ D))
    (hcrit : ∀ u ∈ X, ∀ v ∈ X, F.Adj u v → ¬ CC c (H.deleteEdges {s(u, v)}) X) :
    ((X ×ˢ X).filter fun e => F.Adj e.1 e.2).card ≤ 2 * (c * (𝓓.card + (loose 𝓓 X).card)) := by
  rcases 𝓓.eq_empty_or_nonempty with rfl | hne
  · have h1 : loose (∅ : Finset (Finset V)) X = X := by simp [loose]
    rw [h1, card_empty, zero_add]
    exact lk_nopieces hc hH hF hcrit
  · exact lk_pieces hH 𝓓 hne h𝓓 hout hcrit

end HighConn
