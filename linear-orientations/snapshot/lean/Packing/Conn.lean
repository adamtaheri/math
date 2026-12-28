import Packing.Good

/-! # Connectivity: from the usual definition to cuts, and back for 2-connected graphs -/

open Finset

namespace Packing

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem conn_closed {α : Type*} {H : SimpleGraph α} (P : α → Prop) (hP : ∀ x y, H.Adj x y → P x → P y) {u v : α}
    (h : H.Reachable u v) (hu : P u) : P v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hP _ _ hadj hu)

/-- If `G - W` is connected and `V \ W` is split into two nonempty parts, an edge joins the parts. -/
theorem conn_edge {G : SimpleGraph V} {A B W : Finset V} (hc : (G.induce {v | v ∉ W}).Connected)
    (hA : ∃ a ∈ A, a ∉ W) (hB : ∃ b ∈ B, b ∉ W) (hAB : Disjoint A B) (hU : ∀ x, x ∉ W → x ∈ A ∨ x ∈ B) :
    ∃ a ∈ A, ∃ b ∈ B, a ∉ W ∧ b ∉ W ∧ G.Adj a b := by
  by_contra hno
  push Not at hno
  obtain ⟨a, ha, haW⟩ := hA
  obtain ⟨b, hb, hbW⟩ := hB
  have := conn_closed (H := G.induce {v | v ∉ W}) (fun x => (x : V) ∈ A) (by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy hxA
    rcases hU y hy with h | h
    · exact h
    · exact absurd hxy (hno x hxA y h hx hy)) (hc.preconnected ⟨a, haW⟩ ⟨b, hbW⟩) ha
  exact disjoint_left.1 hAB this hb

/-- In a `k`-connected graph, if `S`, `T`, `W` partition the vertices, `S` and `T` nonempty, then at least `k - |W|` edges join
`S` and `T`. -/
theorem IsKConnected.cut {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : IsKConnected G k) {S T W : Finset V}
    (hS : S.Nonempty) (hT : T.Nonempty) (hST : Disjoint S T) (hSW : Disjoint S W) (hTW : Disjoint T W)
    (hU : S ∪ T ∪ W = univ) :
    k ≤ ((S ×ˢ T).filter fun e => G.Adj e.1 e.2).card + W.card := by
  by_cases hall : ∀ s ∈ S, ∀ t ∈ T, G.Adj s t
  · have h1 : (S ×ˢ T).filter (fun e => G.Adj e.1 e.2) = S ×ˢ T :=
      filter_true_of_mem fun e he => hall _ (mem_product.1 he).1 _ (mem_product.1 he).2
    have h2 : Fintype.card V = S.card + T.card + W.card := by
      rw [← card_univ, ← hU, card_union_of_disjoint (disjoint_union_left.2 ⟨hSW, hTW⟩), card_union_of_disjoint hST]
    rw [h1, card_product]
    have h3 := hG.1
    have h4 := hS.card_pos
    have h5 := hT.card_pos
    have : S.card + T.card ≤ S.card * T.card + 1 := by nlinarith
    omega
  · push Not at hall
    obtain ⟨s0, hs0, t0, ht0, hst⟩ := hall
    set E := (S ×ˢ T).filter fun e => G.Adj e.1 e.2 with hE
    set f : V × V → V := fun e => if e.1 = s0 then e.2 else e.1 with hf
    have hWc : (E.image f).card ≤ E.card := card_image_le
    by_contra hlt
    have hlt' : (W ∪ E.image f).card < k := by have := card_union_le W (E.image f); omega
    have hc := hG.2 _ hlt'
    have hs0' : s0 ∉ W ∪ E.image f := by
      rw [mem_union, mem_image]
      rintro (h | ⟨e, he, h⟩)
      · exact disjoint_left.1 hSW hs0 h
      · by_cases h1 : e.1 = s0
        · simp only [hf, h1, ite_true] at h
          rw [hE, mem_filter, mem_product] at he
          exact disjoint_left.1 hST hs0 (h ▸ he.1.2)
        · simp only [hf, h1, ite_false] at h
    have ht0' : t0 ∉ W ∪ E.image f := by
      rw [mem_union, mem_image]
      rintro (h | ⟨e, he, h⟩)
      · exact disjoint_left.1 hTW ht0 h
      · rw [hE, mem_filter, mem_product] at he
        by_cases h1 : e.1 = s0
        · simp only [hf, h1, ite_true] at h
          exact hst (h1 ▸ h ▸ he.2)
        · simp only [hf, h1, ite_false] at h
          exact disjoint_left.1 hST he.1.1 (h ▸ ht0)
    obtain ⟨a, ha, b, hb, haW, hbW, hab⟩ := conn_edge hc ⟨s0, hs0, hs0'⟩ ⟨t0, ht0, ht0'⟩ hST (by
      intro x hx
      have : x ∈ S ∪ T ∪ W := hU ▸ mem_univ x
      rw [mem_union, mem_union] at this
      rcases this with h | h
      · exact h
      · exact absurd (mem_union_left _ h) hx)
    have hmem : f (a, b) ∈ E.image f :=
      mem_image_of_mem f (mem_filter.2 ⟨mem_product.2 ⟨ha, hb⟩, hab⟩)
    by_cases h1 : a = s0
    · simp only [hf, h1, ite_true] at hmem
      exact hbW (mem_union_right _ hmem)
    · simp only [hf, h1, ite_false] at hmem
      exact haW (mem_union_right _ hmem)

theorem IsKConnected.le_degree {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : IsKConnected G k) (v : V) :
    k ≤ (univ.filter fun w => G.Adj v w).card := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · omega
  have hT : ((univ : Finset V).erase v).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ v), card_univ]
    have := hG.1
    omega
  have h := hG.cut (S := {v}) (T := univ.erase v) (W := ∅) (singleton_nonempty v) hT
    (by simp) (by simp) (by simp) (by ext x; by_cases hx : x = v <;> simp [hx])
  rw [card_empty, add_zero] at h
  refine h.trans (card_le_card_of_injOn Prod.snd ?_ ?_)
  · rintro ⟨a, b⟩ he
    simp only [coe_filter, mem_product, mem_singleton, Set.mem_ofPred_eq] at he
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact he.1.1 ▸ he.2
  · rintro ⟨a, b⟩ he ⟨a', b'⟩ he' hbb
    simp only [coe_filter, mem_product, mem_singleton, Set.mem_ofPred_eq] at he he' hbb
    rw [he.1.1, he'.1.1, hbb]

theorem IsKConnected.mono {G : SimpleGraph V} {k k' : ℕ} (hG : IsKConnected G k) (h : k' ≤ k) : IsKConnected G k' :=
  ⟨h.trans_lt hG.1, fun W hW => hG.2 W (hW.trans_le h)⟩

/-- A graph on at least three vertices that is good on the whole vertex set is 2-connected in the usual sense. -/
theorem Good.isKConnected {H : SimpleGraph V} (h3 : 3 ≤ Fintype.card V) (hH : Good H univ) : IsKConnected H 2 := by
  classical
  refine ⟨h3, fun W hW => ?_⟩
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
  obtain ⟨a, ha, b, hb, hab⟩ := hH.2 A B ⟨u, mem_filter.2 ⟨mem_univ _, u.2, SimpleGraph.Reachable.refl _⟩⟩
    ⟨v, mem_filter.2 ⟨mem_univ _, v.2, hr⟩⟩
    (by
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨_, h, h1⟩ := mem_filter.1 hx
      obtain ⟨_, h', h2⟩ := mem_filter.1 hx'
      exact h2 h1) (subset_univ _) (by have := card_le_card hcov; omega)
  obtain ⟨_, h, h1⟩ := mem_filter.1 ha
  obtain ⟨_, h', h2⟩ := mem_filter.1 hb
  refine h2 (h1.trans (SimpleGraph.Adj.reachable ?_))
  exact hab

/-- If `l ≥ 2` colour classes are all good on `D`, then `D` has at least `2l+1` vertices. -/
theorem card_of_good_col (G : SimpleGraph V) {l : ℕ} (hl : 2 ≤ l) (χ : Sym2 V → Fin l) {D : Finset V}
    (hD : ∀ j < l, Good (col G χ j) D) : 2 * l + 1 ≤ D.card := by
  classical
  have h2 := (hD 0 (by omega)).1
  have h3 : 3 ≤ D.card := by
    by_contra hc
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (show D.card = 2 by omega)
    have key : ∀ j < l, (χ s(a, b) : ℕ) = j := by
      intro j hj
      obtain ⟨x, hx, y, hy, hxy⟩ := (hD j hj).2 {a} {b} (singleton_nonempty _) (singleton_nonempty _)
        (disjoint_singleton.2 hab) (by intro x; simp) (by
          have : ({a, b} : Finset V) \ ({a} ∪ {b}) = ∅ := by ext x; simp
          rw [this]; simp)
      rw [mem_singleton] at hx hy
      subst hx hy
      exact hxy.2
    have h0 := key 0 (by omega)
    have h1 := key 1 (by omega)
    omega
  obtain ⟨x, hx⟩ : D.Nonempty := card_pos.1 (by omega)
  have hsub : (range l).biUnion (fun j => D.filter fun y => (col G χ j).Adj x y) ⊆ D.erase x := by
    intro y hy
    obtain ⟨j, _, hj⟩ := mem_biUnion.1 hy
    obtain ⟨hyD, hadj⟩ := mem_filter.1 hj
    exact mem_erase.2 ⟨hadj.ne', hyD⟩
  have hc := card_le_card hsub
  rw [card_erase_of_mem hx, card_biUnion] at hc
  · have hs : ∑ _j ∈ range l, 2 ≤ ∑ j ∈ range l, (D.filter fun y => (col G χ j).Adj x y).card := by
      refine sum_le_sum fun j hj => ?_
      have := (hD j (mem_range.1 hj)).two_le_degIn h3 hx
      unfold degIn at this
      convert this
    rw [sum_const, card_range, smul_eq_mul] at hs
    omega
  · intro i _ j _ hij
    refine disjoint_left.2 ?_
    intro y hy hy'
    exact hij ((mem_filter.1 hy).2.2.symm.trans (mem_filter.1 hy').2.2)

end Packing
