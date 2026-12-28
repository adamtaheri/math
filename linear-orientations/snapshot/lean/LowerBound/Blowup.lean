import Packing.Defs

/-! # Blow-up of a multigraph

`X` is the vertex set and `E` the edge set of a finite multigraph, `s e` and `t e` are the ends of `e`. Every vertex is replaced by a
clique on `E × Fin r`, every edge `e` by `r` disjoint edges: number `a` joins `(s e, (e, a))` to `(t e, (e, a))`. -/

open Finset

namespace LowerBound

open Packing

variable {X E : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]

/-- The blow-up. -/
def blow (s t : E → X) (r : ℕ) : SimpleGraph (X × (E × Fin r)) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨
    (p.2 = q.2 ∧ ((p.1 = s p.2.1 ∧ q.1 = t p.2.1) ∨ (p.1 = t p.2.1 ∧ q.1 = s p.2.1))))
  symm := ⟨by
    rintro ⟨x, p⟩ ⟨y, q⟩ ⟨h1, h2⟩
    refine ⟨h1.symm, ?_⟩
    rcases h2 with h | ⟨h, h'⟩
    · exact Or.inl h.symm
    · simp only at h h'
      subst h
      exact Or.inr ⟨rfl, by tauto⟩⟩
  loopless := ⟨fun p h => h.1 rfl⟩

theorem reach_const {V : Type*} {G : SimpleGraph V} {P : V → Prop} (h : ∀ a b, G.Adj a b → (P a ↔ P b)) {a b : V}
    (hab : G.Reachable a b) : P a ↔ P b := by
  obtain ⟨w⟩ := hab
  induction w with
  | nil => rfl
  | cons h1 _ ih => exact (h _ _ h1).trans ih

omit [Fintype X] in
/-- A small set misses a vertex of every fibre. -/
theorem exists_slot {r : ℕ} (W : Finset (X × (E × Fin r))) (h : W.card < Fintype.card E * r) (x : X) :
    ∃ p : E × Fin r, (x, p) ∉ W := by
  by_contra hc
  push Not at hc
  have : (univ.image fun p : E × Fin r => (x, p)).card ≤ W.card :=
    card_le_card (image_subset_iff.2 fun p _ => hc p)
  rw [card_image_of_injective _ (fun p q h => (Prod.mk.inj h).2)] at this
  simp at this
  omega

/-- If every cut of the multigraph has at least `k` edges, then the blow-up is `k r`-connected. -/
theorem blow_conn (s t : E → X) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (hE : k ≤ Fintype.card E) (hX : 2 ≤ Fintype.card X)
    (hcut : ∀ σ : X → Bool, (∃ x y, σ x ≠ σ y) → k ≤ (univ.filter fun e => σ (s e) ≠ σ (t e)).card) :
    IsKConnected (blow s t r) (k * r) := by
  classical
  have hEr : k * r ≤ Fintype.card E * r := Nat.mul_le_mul_right r hE
  have hpos : 1 ≤ k * r := Nat.mul_pos hk hr
  refine ⟨?_, fun W hW => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  obtain ⟨x0⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨p0, hp0⟩ := exists_slot W (by omega) x0
  set G := (blow s t r).induce {v | v ∉ W} with hG
  set u0 : {v | v ∉ W} := ⟨(x0, p0), hp0⟩ with hu0
  suffices h : ∀ v, G.Reachable u0 v by
    have : Nonempty {v | v ∉ W} := ⟨u0⟩
    exact ⟨fun a b => (h a).symm.trans (h b)⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hv⟩ := hcon
  let σ : X → Bool := fun x => decide (∃ p, ∃ h : (x, p) ∉ W, G.Reachable u0 ⟨(x, p), h⟩)
  have hσ : ∀ x p (h : (x, p) ∉ W), σ x = true ↔ G.Reachable u0 ⟨(x, p), h⟩ := by
    intro x p h
    simp only [σ, decide_eq_true_eq]
    refine ⟨?_, fun h' => ⟨p, h, h'⟩⟩
    rintro ⟨q, hq, h'⟩
    by_cases hpq : q = p
    · subst hpq; exact h'
    · refine h'.trans (SimpleGraph.Adj.reachable ?_)
      exact ⟨fun e => hpq (Prod.mk.inj e).2, Or.inl rfl⟩
  have h0 : σ x0 = true := (hσ x0 p0 hp0).2 (SimpleGraph.Reachable.refl _)
  have h1 : σ v.1.1 ≠ true := fun h => hv ((hσ v.1.1 v.1.2 v.2).1 h)
  have hc := hcut σ ⟨x0, v.1.1, fun e => h1 (e ▸ h0)⟩
  have hsub : (univ.filter fun e => σ (s e) ≠ σ (t e)) ×ˢ (univ : Finset (Fin r)) ⊆ W.image Prod.snd := by
    rintro ⟨e, a⟩ hea
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hea
    by_contra hn
    simp only [mem_image, not_exists, not_and] at hn
    have hs : (s e, (e, a)) ∉ W := fun h => hn _ h rfl
    have ht : (t e, (e, a)) ∉ W := fun h => hn _ h rfl
    have hadj : G.Adj ⟨(s e, (e, a)), hs⟩ ⟨(t e, (e, a)), ht⟩ :=
      ⟨fun h => hea (by rw [(Prod.mk.inj h).1]), Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
    refine hea (Bool.eq_iff_iff.2 ?_)
    rw [hσ _ _ hs, hσ _ _ ht]
    exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.reachable.symm⟩
  have := (card_le_card hsub).trans card_image_le
  rw [card_product, card_univ, Fintype.card_fin] at this
  have := Nat.mul_le_mul_right r hc
  omega

open Classical in
/-- Number of parallel copies of `e` in `H`. -/
noncomputable def cnt (s t : E → X) {r : ℕ} (H : SimpleGraph (X × (E × Fin r))) (e : E) : ℕ :=
  (univ.filter fun a : Fin r => H.Adj (s e, (e, a)) (t e, (e, a))).card

omit [Fintype X] [DecidableEq X] in
open Classical in
theorem card_le_list (s t : E → X) {r : ℕ} (H : SimpleGraph (X × (E × Fin r))) (L : List E) :
    (univ.filter fun p : E × Fin r => p.1 ∈ L ∧ H.Adj (s p.1, p) (t p.1, p)).card ≤ (L.map (cnt s t H)).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    rw [List.map_cons, List.sum_cons]
    refine le_trans (card_le_card (t := ((univ.filter fun a : Fin r => H.Adj (s e, (e, a)) (t e, (e, a))).image
      fun a => (e, a)) ∪ univ.filter fun p : E × Fin r => p.1 ∈ L ∧ H.Adj (s p.1, p) (t p.1, p)) ?_)
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le ih))
    rintro ⟨e', a⟩ h
    simp only [mem_filter, mem_univ, true_and, List.mem_cons] at h
    obtain ⟨rfl | h1, h2⟩ := h
    · exact mem_union_left _ (mem_image.2 ⟨a, by simpa using h2, rfl⟩)
    · exact mem_union_right _ (by simp only [mem_filter, mem_univ, true_and]; exact ⟨h1, h2⟩)

/-- A 2-connected spanning subgraph of the blow-up has at least two edges over every cut of the multigraph. -/
theorem cut_two (s t : E → X) {r : ℕ} (hE : 2 ≤ Fintype.card E * r) {H : SimpleGraph (X × (E × Fin r))}
    (hH : H ≤ blow s t r) (h2 : IsKConnected H 2) (σ : X → Prop) (hσ : ∃ x y, σ x ∧ ¬ σ y) (L : List E)
    (hL : ∀ e, ¬ (σ (s e) ↔ σ (t e)) → e ∈ L) : 2 ≤ (L.map (cnt s t H)).sum := by
  classical
  by_contra hlt
  set D := univ.filter fun p : E × Fin r => p.1 ∈ L ∧ H.Adj (s p.1, p) (t p.1, p) with hD
  have hDc : D.card ≤ 1 := by
    have := card_le_list s t H L
    have e : D.card = (univ.filter fun p : E × Fin r => p.1 ∈ L ∧ H.Adj (s p.1, p) (t p.1, p)).card := by
      rw [hD]
    omega
  set W := D.image fun p => (s p.1, p) with hW
  have hWc : W.card < 2 := lt_of_le_of_lt card_image_le (by omega)
  obtain ⟨x, y, hx, hy⟩ := hσ
  obtain ⟨p, hp⟩ := exists_slot W (by omega) x
  obtain ⟨q, hq⟩ := exists_slot W (by omega) y
  have hr := (h2.2 W hWc).preconnected ⟨(x, p), hp⟩ ⟨(y, q), hq⟩
  refine hy ((reach_const (P := fun v => σ v.1.1) ?_ hr).1 hx)
  rintro ⟨⟨x1, p1⟩, h1⟩ ⟨⟨x2, p2⟩, h2⟩ hadj
  have hadj' : H.Adj (x1, p1) (x2, p2) := hadj
  have hb := hH hadj'
  by_contra hne
  rcases hb.2 with h | ⟨h, h'⟩
  · simp only at h; subst h; exact hne Iff.rfl
  · simp only at h h'
    subst h
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1 (mem_image.2 ⟨p1, by simp only [hD, mem_filter, mem_univ, true_and]; exact ⟨hL _ hne, hadj'⟩, rfl⟩)
    · exact h2 (mem_image.2 ⟨p1, by
        simp only [hD, mem_filter, mem_univ, true_and]
        exact ⟨hL _ fun h => hne h.symm, hadj'.symm⟩, rfl⟩)

omit [Fintype X] [DecidableEq X] [DecidableEq E] in
/-- Edge-disjoint subgraphs use every edge `e` at most `r` times altogether. -/
theorem sum_cnt_le (s t : E → X) {r l : ℕ} (H : Fin l → SimpleGraph (X × (E × Fin r)))
    (hd : ∀ i j, i ≠ j → Disjoint (H i) (H j)) (w : E → ℕ) :
    ∑ i, ∑ e, w e * cnt s t (H i) e ≤ (∑ e, w e) * r := by
  classical
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun e _ => ?_
  rw [← mul_sum]
  refine Nat.mul_le_mul_left _ ?_
  unfold cnt
  rw [← card_biUnion]
  · exact (card_le_univ _).trans (by simp)
  · intro i _ j _ hij
    refine disjoint_left.2 fun a h1 h2 => ?_
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact SimpleGraph.disjoint_left.1 (hd i j hij) _ _ h1 h2

end LowerBound
