import DirectedPacking.Counterexample

/-!
# Results

Edmonds' disjoint arborescences theorem says: if in a finite directed multigraph with root `r` every nonempty
set of vertices without `r` is entered by at least `l` arcs, then there are `l` arc-disjoint spanning
subdigraphs in which every vertex can be reached from `r`. The natural node-connectivity version replaces
these conditions by rooted `(k,l)`-connectivity and rooted `k`-connectivity. It is false for all `k ≥ 3` and
`l ≥ 2`.

The first theorem uses no definition of this project. `V` is the type of vertices, `A` the type of arcs,
`tail` and `head` give the ends of an arc, and parallel arcs are allowed.
-/

open Finset

/-- **The node-connectivity version of Edmonds' theorem fails for all `k ≥ 3`, `l ≥ 2`.** It is not true that
every rooted `(k,l)`-connected digraph contains `l` arc-disjoint spanning rooted `k`-connected
subdigraphs. -/
theorem node_version_of_edmonds_fails (k l : ℕ) (hk : 3 ≤ k) (hl : 2 ≤ l) :
    ¬ ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
      (tail head : A → V) (r : V),
      (∀ S W : Finset V, S.Nonempty → r ∉ S → r ∉ W → Disjoint S W → W.card < k →
        l * (k - W.card) ≤ ({a | head a ∈ S ∧ tail a ∉ S ∧ tail a ∉ W} : Finset A).card) →
      ∃ F : Fin l → Finset A, (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
        ∀ i, ∀ S W : Finset V, S.Nonempty → r ∉ S → r ∉ W → Disjoint S W → W.card < k →
          k - W.card ≤ ({a ∈ F i | head a ∈ S ∧ tail a ∉ S ∧ tail a ∉ W} : Finset A).card := by
  intro h
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  obtain ⟨F, h1, h2⟩ := h _ _ _ _ _ (DirectedPacking.arcs_rootedConnected l n hl)
  refine DirectedPacking.arcs_not_splits l n hl ⟨F, h1, fun i S W a b c d e => ?_⟩
  simpa [DirectedPacking.enter] using h2 i S W a b c d e

/-- The same with "rooted `k`-connected" read as "`k` openly disjoint directed paths from the root to every
other vertex": no two of them have a common arc or a common inner vertex. Even directed walks, which may
repeat vertices, are allowed here, so the parts are asked for less and the negative result is stronger. -/
theorem node_version_of_edmonds_fails_paths (k l : ℕ) (hk : 3 ≤ k) (hl : 2 ≤ l) :
    ∃ (V A : Type) (_ : Fintype V) (_ : Fintype A) (_ : DecidableEq V) (_ : DecidableEq A)
      (tail head : A → V) (r : V),
      DirectedPacking.RootedConnected tail head univ r k l ∧
      ¬ ∃ F : Fin l → Finset A, (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
        ∀ i, DirectedPacking.OpenlyDisjointPaths tail head (F i) r k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, _, _, _,
    DirectedPacking.arcs_rootedConnected l n hl, ?_⟩
  rintro ⟨F, h1, h2⟩
  exact DirectedPacking.arcs_not_splits l n hl ⟨F, h1, fun i => (h2 i).rootedConnected⟩

/-- The example for `k = 3`, `l = 2` has 10 vertices and 54 arcs. -/
theorem ten_vertex_counterexample :
    ∃ (V A : Type) (_ : Fintype V) (_ : Fintype A) (_ : DecidableEq V) (_ : DecidableEq A)
      (tail head : A → V) (r : V), Fintype.card V = 10 ∧ Fintype.card A = 54 ∧
      DirectedPacking.RootedConnected tail head univ r 3 2 ∧
      ¬ DirectedPacking.Splits tail head r 3 2 := by
  refine ⟨DirectedPacking.Vert 0, DirectedPacking.Arc (DirectedPacking.arcs 2 0), inferInstance,
    inferInstance, inferInstance, inferInstance, _, _, _, rfl, ?_,
    DirectedPacking.arcs_rootedConnected 2 0 le_rfl, DirectedPacking.arcs_not_splits 2 0 le_rfl⟩
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  decide +kernel

#print axioms node_version_of_edmonds_fails
#print axioms node_version_of_edmonds_fails_paths
#print axioms ten_vertex_counterexample
