import Base

/-!
# Minimal-counterexample reduction

The double-counting identity for vertex deletion uses only the degree-sum
formula. The argument keeps the original color type throughout the induction.
-/

namespace Rainbow6.Charge

open Finset

universe u w
variable {V : Type u} {C : Type w} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Count directed edge incidences from one vertex set to another. -/
def arcs (s t : Finset V) : ℕ := ∑ x ∈ s, (G.neighborFinset x ∩ t).card

private lemma arcs_sum (s t : Finset V) :
    arcs G s t = ∑ x ∈ s, ∑ y ∈ t, if G.Adj x y then 1 else 0 := by
  apply sum_congr rfl
  intro x _
  rw [sum_boole]
  simp only [Nat.cast_id, G.neighborFinset_eq_filter, filter_inter, univ_inter]

private lemma arcs_symm (s t : Finset V) : arcs G s t = arcs G t s := by
  rw [arcs_sum, arcs_sum, sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  exact if_congr (G.adj_comm x y) rfl rfl

private lemma arcs_total (s t : Finset V) :
    arcs G s t + arcs G s tᶜ = ∑ x ∈ s, G.degree x := by
  rw [arcs, arcs, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sdiff_eq_inter_compl, card_inter_add_card_sdiff, G.card_neighborFinset_eq_degree]

private lemma arcs_induce (s : Finset V) :
    arcs G s s = 2 * (G.induce (s : Set V)).edgeFinset.card := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges, arcs,
    sum_subtype (p := fun x => x ∈ (s : Set V)) s (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro x _
  have h := congrArg Finset.card
    (SimpleGraph.map_neighborFinset_induce (G := G) (s := (s : Set V)) x)
  simp only [card_map, SimpleGraph.card_neighborFinset_eq_degree, Finset.toFinset_coe] at h
  refine h.symm.trans ?_
  congr 1
  exact Subsingleton.elim _ _

/-- The loss in the doubled edge count is twice the sum of deleted
degrees minus the number of directed internal incidences. -/
lemma deletion_identity (s : Finset V) :
    2 * G.edgeFinset.card + arcs G s s =
    2 * (G.induce (↑(sᶜ) : Set V)).edgeFinset.card + 2 * (∑ x ∈ s, G.degree x) := by
  have ha := arcs_total G s s
  have hb := arcs_total G sᶜ s
  have hc := arcs_symm G s sᶜ
  have hd := arcs_induce G sᶜ
  have he := sum_add_sum_compl s (fun x => G.degree x)
  rw [G.sum_degrees_eq_twice_card_edges] at he
  omega

/-- Doubled form of the strict deletion inequality. -/
def StrictDeletion : Prop := ∀ s : Finset V, s.Nonempty →
    arcs G s s + 6 * s.card < 2 * (∑ x ∈ s, G.degree x)

variable {G}

lemma min_degree (hd : StrictDeletion G) (x : V) : 4 ≤ G.degree x := by
  have h := hd {x} (singleton_nonempty x)
  rw [card_singleton, sum_singleton] at h
  omega

lemma forest_four (hd : StrictDeletion G) (s : Finset V) (hs : s.Nonempty)
    (hdeg : ∀ x ∈ s, G.degree x = 4) :
    ∃ x ∈ s, (G.neighborFinset x ∩ s).card ≤ 1 := by
  by_contra hn
  have hsize : s.card * 2 ≤ arcs G s s := by
    calc
      _ = ∑ _x ∈ s, 2 := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        by_contra hi
        exact hn ⟨x, hx, by omega⟩
  have h := hd s hs
  rw [sum_const_nat hdeg] at h
  omega

/- Inducing a subgraph preserves the vertex and edge-color distinctness of
a path when viewed in the original graph. -/
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma lift_rainbow {s : Set V} {col : V → V → C} {xs : List s}
    (h : Rainbow (G.induce s) (fun a b => col a.val b.val) xs) :
    Rainbow G col (xs.map Subtype.val) := by
  refine ⟨h.1.map Subtype.val_injective, (List.isChain_map _).mpr h.2.1, ?_⟩
  have ht : (xs.map Subtype.val).tail = xs.tail.map Subtype.val := by cases xs <;> rfl
  rw [ht, List.zipWith_map]
  exact h.2.2

/-- Assumptions of the extremal problem in its rainbow-path-free form. -/
structure PathFree (G : SimpleGraph V) (col : V → V → C) : Prop where
  proper : ∀ v x y, G.Adj v x → G.Adj v y → col v x = col v y → x = y
  symm : ∀ v x, G.Adj v x → col v x = col x v
  noSix : ∀ v a b c d e f, ¬ Rainbow G col [v,a,b,c,d,e,f]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma PathFree.induce {col : V → V → C} (h : PathFree G col) (s : Set V) :
    PathFree (G.induce s) (fun a b => col a.val b.val) where
  proper := by
    intro v x y hx hy he
    exact Subtype.val_injective (h.proper v.val x.val y.val hx hy he)
  symm := fun v x hx => h.symm v.val x.val hx
  noSix := by
    intro v a b c d e f hr
    exact h.noSix v.val a.val b.val c.val d.val e.val f.val (lift_rainbow hr)

lemma make_minimal {col : V → V → C} (h : PathFree G col) (hd : StrictDeletion G) :
    Minimal G col where
  minDegree := min_degree hd
  proper := h.proper
  symm := h.symm
  noSix := h.noSix
  forest := forest_four hd
  cut := hd

/-- The induction needs only an upper bound for strictly smaller induced
subgraphs in order to force the strict deletion inequality at a counterexample. -/
lemma strict_of_smaller (hex : 3 * Fintype.card V < G.edgeFinset.card)
    (smaller : ∀ s : Finset V, s.card < Fintype.card V →
       (G.induce (s : Set V)).edgeFinset.card ≤ 3 * s.card) :
    StrictDeletion G := by
  intro s hs
  have ht : sᶜ.card < Fintype.card V := by
    rw [card_compl]
    have hpos := card_pos.mpr hs
    have hsize := s.card_le_univ
    omega
  have he := smaller sᶜ ht
  have hi := deletion_identity G s
  have hsize := s.card_le_univ
  rw [card_compl] at he
  omega

/-- Hypothesis A–D, uniformly over vertex types in a single universe. -/
def LocalStep (C : Type w) : Prop :=
  ∀ {W : Type u} [Fintype W] [DecidableEq W] {J : SimpleGraph W} [DecidableRel J.Adj]
    {f : W → W → C}, Minimal J f → Restrictions J f

/-- The conclusion of the counting argument, stated separately to make the
induction independent of how the local restrictions are used. -/
def CountingStep (C : Type w) : Prop :=
  ∀ {W : Type u} [Fintype W] [DecidableEq W] {J : SimpleGraph W} [DecidableRel J.Adj]
    {f : W → W → C}, Restrictions J f → J.edgeFinset.card ≤ 3 * Fintype.card W

/-- Induction from minimal graphs to all properly colored finite simple graphs
with no rainbow six-edge path. -/
theorem reduction (loc : LocalStep.{u,w} C) (count : CountingStep.{u,w} C)
    {col : V → V → C} (h : PathFree G col) :
    G.edgeFinset.card ≤ 3 * Fintype.card V := by
  have claim : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      {J : SimpleGraph W} [DecidableRel J.Adj] {f : W → W → C},
      Fintype.card W = n → PathFree J f → J.edgeFinset.card ≤ 3 * Fintype.card W := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ _ J _ f hn hf
      by_contra hbad
      have hd : StrictDeletion J := by
        apply strict_of_smaller (Nat.lt_of_not_le hbad)
        intro s hs
        have hcard : Fintype.card (↑(s : Set W)) = s.card := Fintype.card_coe s
        have hr := ih s.card (hs.trans_eq hn) hcard (hf.induce (s : Set W))
        exact hr.trans_eq (congrArg (fun k => 3 * k) hcard)
      exact hbad (count (loc (make_minimal hf hd)))
  exact claim _ rfl h

/-- Forcing form of the conditional theorem. The conclusion explicitly lists
the seven distinct vertices of a rainbow path. -/
theorem force_six (loc : LocalStep.{u,w} C) (count : CountingStep.{u,w} C)
    {col : V → V → C}
    (proper : ∀ v x y, G.Adj v x → G.Adj v y → col v x = col v y → x = y)
    (symm : ∀ v x, G.Adj v x → col v x = col x v)
    (hex : 3 * Fintype.card V < G.edgeFinset.card) :
    ∃ v a b c d e f, Rainbow G col [v,a,b,c,d,e,f] := by
  by_contra hn
  have h : PathFree G col :=
    ⟨proper, symm, fun v a b c d e f hr => hn ⟨v, a, b, c, d, e, f, hr⟩⟩
  exact (Nat.not_le_of_gt hex) (reduction loc count h)

#print axioms reduction
#print axioms force_six

end Rainbow6.Charge

