import Row

/-!
# Soundness of the vertex and color cover rule

For a realized partial graph, counting targets bounds the covered degree by
simplicity and counting colors bounds it by properness. Distinct row vertices
then allow the strict deletion inequality to be applied to their image.
-/

namespace Rainbow6.Charge.Cert
open Finset

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {col : V → V → C}
variable {b : Config} {s : State} {v : Nat → V} {c : Nat → C} {rs : List Row}

private lemma degree_of_covered (H : Minimal G col) (r : Row)
    (h : ∀ t, G.Adj (v r.x) t → t ∈ r.ys.map v ∨ col (v r.x) t ∈ r.cs.map c) :
    G.degree (v r.x) ≤ r.cost := by
  let T := (r.ys.map v).toFinset
  let P := (G.neighborFinset (v r.x)).filter fun t => col (v r.x) t ∈ r.cs.map c
  have hT : T.card ≤ r.ys.length := by
    simpa only [List.length_map] using List.toFinset_card_le (r.ys.map v)
  have hP : P.card ≤ r.cs.length := by
    have h₁ : P.card ≤ (r.cs.map c).toFinset.card := by
      apply card_le_card_of_injOn (col (v r.x))
      · exact fun t ht => List.mem_toFinset.mpr (mem_filter.mp ht).2
      · intro t ht u hu
        exact H.proper _ t u ((G.mem_neighborFinset _ _).mp (mem_filter.mp ht).1)
          ((G.mem_neighborFinset _ _).mp (mem_filter.mp hu).1)
    exact h₁.trans (by simpa only [List.length_map] using List.toFinset_card_le (r.cs.map c))
  have hsub : G.neighborFinset (v r.x) ⊆ T ∪ P := by
    intro t ht
    rcases h t ((G.mem_neighborFinset _ _).mp ht) with h₁ | h₂
    · exact mem_union.mpr (Or.inl (List.mem_toFinset.mpr h₁))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨ht,h₂⟩))
  rw [← G.card_neighborFinset_eq_degree]
  exact (card_le_card hsub).trans ((card_union_le T P).trans (Nat.add_le_add hT hP))

omit [DecidableEq V] [DecidableEq C] in
private lemma coverEdge_adj (R : Real G col b s v c) {x y : Nat}
    (h : coverEdge s x y = true) : G.Adj (v x) (v y) := by
  simp [coverEdge,List.any_eq_true] at h
  obtain ⟨i,j,⟨z,hz⟩,hij⟩ := h
  have he := (R.edges i j z hz).2.2.2.1
  rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact he
  · exact he.symm

omit [DecidableEq C] in
private lemma coverArcs_le (R : Real G col b s v c) {xs : List Nat}
    (hd : (xs.map v).Nodup) :
    coverArcs s xs ≤ ∑ t ∈ (xs.map v).toFinset,
      (G.neighborFinset t ∩ (xs.map v).toFinset).card := by
  rw [List.sum_toFinset _ hd, List.map_map]
  unfold coverArcs
  apply List.sum_le_sum
  intro x _
  let ys := xs.filter (coverEdge s x)
  have hd' : (ys.map v).Nodup :=
    List.Nodup.sublist (List.Sublist.map v List.filter_sublist) hd
  have hsub : (ys.map v).toFinset ⊆ G.neighborFinset (v x) ∩ (xs.map v).toFinset := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    obtain ⟨hm,he⟩ := List.mem_filter.mp hy
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (coverEdge_adj R he),
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hm,rfl⟩)⟩
  have hcard := card_le_card hsub
  rw [List.toFinset_card_of_nodup hd', List.length_map] at hcard
  rw [List.countP_eq_length_filter]
  exact hcard

/-- In a realization of a state, every accepted cover must miss some
actual incident edge, both in its target list and in its color list. -/
theorem cover_sound (H : Minimal G col) (R : Real G col b s v c)
    (h : coverOK b s rs = true) :
    ∃ r ∈ rs, r.x < s.n ∧ (∀ y ∈ r.ys, y < s.n) ∧ (∀ z ∈ r.cs, z < s.k) ∧
      ∃ t, G.Adj (v r.x) t ∧ t ∉ r.ys.map v ∧ col (v r.x) t ∉ r.cs.map c := by
  simp [coverOK,Row.bounded,List.all_eq_true,List.any_eq_true] at h
  obtain ⟨bounds,distinct,nonempty,fail⟩ := h
  by_contra hn
  have upper : ∀ r ∈ rs, G.degree (v r.x) ≤ r.cost := by
    intro r hr
    obtain ⟨hx,hy,hz⟩ := bounds r hr
    apply degree_of_covered (v := v) (c := c) H r
    intro t ht
    by_cases hm : t ∈ r.ys.map v
    · exact Or.inl hm
    · exact Or.inr (Classical.byContradiction fun hnot =>
        hn ⟨r,hr,hx,hy,hz,t,ht,hm,hnot⟩)
  rcases fail with ⟨r,hr,small⟩ | total
  · exact (Nat.not_lt_of_ge ((R.need r.x (bounds r hr).1).trans (upper r hr))) small
  let xs := rs.map Row.x
  have named : ∀ i ∈ xs, i < s.n := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
    exact (bounds r hr).1
  have hd : (xs.map v).Nodup :=
    List.Nodup.map_on (fun i hi j hj => R.injV i j (named i hi) (named j hj)) distinct
  have hp : (xs.map v).toFinset.Nonempty := by
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil rs nonempty
    exact ⟨v r.x,List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨r.x,List.mem_map.mpr ⟨r,hr,rfl⟩,rfl⟩)⟩
  have hlen : (xs.map v).toFinset.card = rs.length := by
    rw [List.toFinset_card_of_nodup hd,List.length_map]
    exact List.length_map Row.x
  have hdeg : (∑ t ∈ (xs.map v).toFinset, G.degree t) ≤ (rs.map Row.cost).sum := by
    rw [List.sum_toFinset _ hd, List.map_map]
    unfold xs
    rw [List.map_map]
    exact List.sum_le_sum upper
  have cut := H.cut (xs.map v).toFinset hp
  have arcs := coverArcs_le R hd
  change 2 * (rs.map Row.cost).sum ≤ 6 * rs.length + coverArcs s xs at total
  omega

#print axioms cover_sound

end Rainbow6.Charge.Cert

