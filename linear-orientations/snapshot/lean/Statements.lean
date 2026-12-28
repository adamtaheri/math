import Statements.Translation
import LowerBound
import DirectedPacking
import AllN

/-!
# The main theorems in notions of Mathlib only

No statement in this file mentions a definition of this project: a reader needs only `SimpleGraph`, `SimpleGraph.Walk`,
`SimpleGraph.Subgraph`, `SimpleGraph.IsTree`, `SimpleGraph.deleteEdges`, `Finset`, `Set.ncard`, `Nat.card`, `Real.log` (the natural
logarithm), `Real.sqrt`. The proofs derive them from the libraries `Lin`, `AllN`, `Packing`, `LowerBound`, `HighConn`,
`DirectedPacking`.

* `G` is `k`-connected: `k < Nat.card V`, and for every set `S` of fewer than `k` vertices any two vertices outside `S` are joined by a
  walk of `G` that avoids `S`.
* A digraph `D : V → V → Prop` is strongly `c`-connected: `c < Nat.card V`, and for every set `S` of fewer than `c` vertices and all
  vertices `u`, `v` outside `S` there is a directed walk `u = w 0, w 1, …, w n = v` with `D (w i) (w (i+1))` that avoids `S`.
* A spanning subgraph `H` is 2-connected: `3 ≤ Nat.card V`, `H` is connected, and `H` stays connected when any one vertex is deleted.
* `l` edge-disjoint spanning subgraphs: a family `H : Fin l → G.Subgraph` of spanning subgraphs with pairwise disjoint edge sets.
* Subtraction in `42 * c - 35` and similar terms is that of natural numbers. It never cuts off here, because `c ≥ 1` (`c ≥ 2`) is assumed.
-/

open Finset

namespace Statements

/-! ## (H1) Highly connected orientations -/

/-- **(H1)** Let `c ≥ 2` and `k ≥ 42 c - 35`. Every finite simple `k`-connected graph has a strongly `c`-connected orientation: every edge
gets exactly one of its two directions, there are no other arcs, there are more than `c` vertices, and after deleting fewer than `c`
vertices every remaining vertex reaches every other one by a directed walk that avoids the deleted vertices. -/
theorem orientation {V : Type*} [Finite V] (G : SimpleGraph V) (c k : ℕ) (hc : 2 ≤ c) (hk : 42 * c - 35 ≤ k)
    (hcard : k < Nat.card V)
    (hsep : ∀ S : Set V, S.ncard < k → ∀ u v : V, u ∉ S → v ∉ S → ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ S) :
    ∃ D : V → V → Prop,
      (∀ u v, D u v → G.Adj u v) ∧
      (∀ u v, G.Adj u v → (D u v ∧ ¬ D v u) ∨ (D v u ∧ ¬ D u v)) ∧
      c < Nat.card V ∧
      ∀ S : Set V, S.ncard < c → ∀ u v : V, u ∉ S → v ∉ S →
        ∃ (n : ℕ) (w : ℕ → V), w 0 = u ∧ w n = v ∧ (∀ i ≤ n, w i ∉ S) ∧ ∀ i < n, D (w i) (w (i + 1)) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨D, hD, hD'⟩ := Lin.orientation_sharp G hc (by omega) ((isKConnected_iff G k).2 ⟨hcard, hsep⟩)
  exact ⟨D, hD.1, hD.2, (isStronglyKConnected_iff D c).1 hD'⟩

/-- **(H1), first version**, with the larger bound `k ≥ 60 c - 53`. It follows from `orientation`; the proof used here is the earlier one,
which does not need `Lin.GenRound` and `Lin.Sharp`. -/
theorem orientation_sixty {V : Type*} [Finite V] (G : SimpleGraph V) (c k : ℕ) (hc : 2 ≤ c) (hk : 60 * c - 53 ≤ k)
    (hcard : k < Nat.card V)
    (hsep : ∀ S : Set V, S.ncard < k → ∀ u v : V, u ∉ S → v ∉ S → ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ S) :
    ∃ D : V → V → Prop,
      (∀ u v, D u v → G.Adj u v) ∧
      (∀ u v, G.Adj u v → (D u v ∧ ¬ D v u) ∨ (D v u ∧ ¬ D u v)) ∧
      c < Nat.card V ∧
      ∀ S : Set V, S.ncard < c → ∀ u v : V, u ∉ S → v ∉ S →
        ∃ (n : ℕ) (w : ℕ → V), w 0 = u ∧ w n = v ∧ (∀ i ≤ n, w i ∉ S) ∧ ∀ i < n, D (w i) (w (i + 1)) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨D, hD, hD'⟩ := Lin.orientation_linear G hc (by omega) ((isKConnected_iff G k).2 ⟨hcard, hsep⟩)
  exact ⟨D, hD.1, hD.2, (isStronglyKConnected_iff D c).1 hD'⟩

/-- **(H1), packing form.** Let `c ≥ 2` and `k > (42 c - 36) l`. Every finite simple `k`-connected graph has an orientation `D` that contains
`l` pairwise arc-disjoint spanning subdigraphs `E 0, …, E (l-1)`, each of them strongly `c`-connected. -/
theorem orientation_packing {V : Type*} [Finite V] (G : SimpleGraph V) (c l k : ℕ) (hc : 2 ≤ c) (hk : (42 * c - 36) * l < k)
    (hcard : k < Nat.card V)
    (hsep : ∀ S : Set V, S.ncard < k → ∀ u v : V, u ∉ S → v ∉ S → ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ S) :
    ∃ (D : V → V → Prop) (E : Fin l → V → V → Prop),
      (∀ u v, D u v → G.Adj u v) ∧
      (∀ u v, G.Adj u v → (D u v ∧ ¬ D v u) ∨ (D v u ∧ ¬ D u v)) ∧
      (∀ i u v, E i u v → D u v) ∧
      (∀ i j, i ≠ j → ∀ u v, E i u v → ¬ E j u v) ∧
      ∀ i, c < Nat.card V ∧ ∀ S : Set V, S.ncard < c → ∀ u v : V, u ∉ S → v ∉ S →
        ∃ (n : ℕ) (w : ℕ → V), w 0 = u ∧ w n = v ∧ (∀ i ≤ n, w i ∉ S) ∧ ∀ j < n, E i (w j) (w (j + 1)) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨D, E, hD, hE, hd⟩ := Lin.orientation_packing_sharp G hc hk ((isKConnected_iff G k).2 ⟨hcard, hsep⟩)
  exact ⟨D, E, hD.1, hD.2, fun i => (hE i).1, hd, fun i => (isStronglyKConnected_iff (E i) c).1 (hE i).2⟩

/-! ## (H2) Packing `c`-connected spanning subgraphs, bound linear in `c l` and independent of the number of vertices -/

/-- **(H2)** Let `c ≥ 1`, `l ≥ 1` and `k > (15 c - 12) l`. Every finite simple `k`-connected graph has `l` pairwise edge-disjoint
`c`-connected spanning subgraphs. -/
theorem packing {V : Type*} [Finite V] (G : SimpleGraph V) (c l k : ℕ) (hc : 1 ≤ c) (hl : 1 ≤ l) (hk : (15 * c - 12) * l < k)
    (hcard : k < Nat.card V)
    (hsep : ∀ S : Set V, S.ncard < k → ∀ u v : V, u ∉ S → v ∉ S → ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ S) :
    c < Nat.card V ∧ ∃ H : Fin l → G.Subgraph,
      (∀ i, (H i).IsSpanning) ∧
      (∀ i, ∀ S : Set V, S.ncard < c → ∀ u v : V, u ∉ S → v ∉ S →
        ∃ p : (H i).spanningCoe.Walk u v, ∀ w ∈ p.support, w ∉ S) ∧
      Pairwise fun i j => Disjoint (H i).edgeSet (H j).edgeSet := by
  classical
  have := Fintype.ofFinite V
  exact family_conn hl (Lin.packing_linear G hc hk ((isKConnected_iff G k).2 ⟨hcard, hsep⟩))

/-! ## (H3) A spanning tree whose removal leaves a `c`-connected graph -/

/-- **(H3)** Let `c ≥ 1` and `k ≥ 6 c + 1`. Every finite simple `k`-connected graph `G` has a spanning tree `T` such that `G` without the
edges of `T` is `c`-connected. (`T` is a graph on the whole vertex set of `G`, so the tree is spanning.) -/
theorem spanning_tree {V : Type*} [Finite V] (G : SimpleGraph V) (c k : ℕ) (hc : 1 ≤ c) (hk : 6 * c + 1 ≤ k)
    (hcard : k < Nat.card V)
    (hsep : ∀ S : Set V, S.ncard < k → ∀ u v : V, u ∉ S → v ∉ S → ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ S) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      c < Nat.card V ∧
      ∀ S : Set V, S.ncard < c → ∀ u v : V, u ∉ S → v ∉ S →
        ∃ p : (G.deleteEdges T.edgeSet).Walk u v, ∀ w ∈ p.support, w ∉ S := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨T, hT, hT', h⟩ := Lin.tree_linear_sharp G hc hk ((isKConnected_iff G k).2 ⟨hcard, hsep⟩)
  exact ⟨T, hT, hT', (isKConnected_iff _ c).1 h⟩

/-- **(H3), first version**, with the larger bound `k ≥ 15 c - 8`. It follows from `spanning_tree`; the proof used here is the earlier one. -/
theorem spanning_tree_fifteen {V : Type*} [Finite V] (G : SimpleGraph V) (c k : ℕ) (hc : 1 ≤ c) (hk : 15 * c - 8 ≤ k)
    (hcard : k < Nat.card V)
    (hsep : ∀ S : Set V, S.ncard < k → ∀ u v : V, u ∉ S → v ∉ S → ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ S) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      c < Nat.card V ∧
      ∀ S : Set V, S.ncard < c → ∀ u v : V, u ∉ S → v ∉ S →
        ∃ p : (G.deleteEdges T.edgeSet).Walk u v, ∀ w ∈ p.support, w ∉ S := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨T, hT, hT', h⟩ := Lin.tree_linear G hc hk ((isKConnected_iff G k).2 ⟨hcard, hsep⟩)
  exact ⟨T, hT, hT', (isKConnected_iff _ c).1 h⟩

/-- **(H3), several trees.** Let `c ≥ 1` and `k ≥ 6 c - 3 + 4 t`. Every finite simple `k`-connected graph `G` has `t` pairwise edge-disjoint
spanning trees such that `G` without all their edges is `c`-connected. -/
theorem spanning_trees {V : Type*} [Finite V] (G : SimpleGraph V) (c t k : ℕ) (hc : 1 ≤ c) (hk : 6 * c - 3 + 4 * t ≤ k)
    (hcard : k < Nat.card V)
    (hsep : ∀ S : Set V, S.ncard < k → ∀ u v : V, u ∉ S → v ∉ S → ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ S) :
    ∃ T : Fin t → SimpleGraph V, (∀ i, T i ≤ G ∧ (T i).IsTree) ∧
      (Pairwise fun i j => Disjoint (T i).edgeSet (T j).edgeSet) ∧
      c < Nat.card V ∧
      ∀ S : Set V, S.ncard < c → ∀ u v : V, u ∉ S → v ∉ S →
        ∃ p : (G.deleteEdges (⋃ i, (T i).edgeSet)).Walk u v, ∀ w ∈ p.support, w ∉ S := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨T, hT, hd, h⟩ := Lin.trees_linear G hc hk ((isKConnected_iff G k).2 ⟨hcard, hsep⟩)
  exact ⟨T, hT, fun i j hij => SimpleGraph.disjoint_edgeSet.2 (hd i j hij), (isKConnected_iff _ c).1 h⟩

/-- **(H1) and (H3) together.** Let `c ≥ 2` and `k > 42 c - 36 + 4 t`. Every finite simple `k`-connected graph `G` has `t` pairwise
edge-disjoint spanning trees such that `G` without all their edges has a strongly `c`-connected orientation. -/
theorem spanning_trees_orientation {V : Type*} [Finite V] (G : SimpleGraph V) (c t k : ℕ) (hc : 2 ≤ c) (hk : 42 * c - 36 + 4 * t < k)
    (hcard : k < Nat.card V)
    (hsep : ∀ S : Set V, S.ncard < k → ∀ u v : V, u ∉ S → v ∉ S → ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ S) :
    ∃ T : Fin t → SimpleGraph V, (∀ i, T i ≤ G ∧ (T i).IsTree) ∧
      (Pairwise fun i j => Disjoint (T i).edgeSet (T j).edgeSet) ∧
      ∃ D : V → V → Prop,
        (∀ u v, D u v → (G.deleteEdges (⋃ i, (T i).edgeSet)).Adj u v) ∧
        (∀ u v, (G.deleteEdges (⋃ i, (T i).edgeSet)).Adj u v → (D u v ∧ ¬ D v u) ∨ (D v u ∧ ¬ D u v)) ∧
        c < Nat.card V ∧
        ∀ S : Set V, S.ncard < c → ∀ u v : V, u ∉ S → v ∉ S →
          ∃ (n : ℕ) (w : ℕ → V), w 0 = u ∧ w n = v ∧ (∀ i ≤ n, w i ∉ S) ∧ ∀ i < n, D (w i) (w (i + 1)) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨T, hT, hd, D, hD, hD'⟩ := Lin.trees_orientation G hc hk ((isKConnected_iff G k).2 ⟨hcard, hsep⟩)
  exact ⟨T, hT, fun i j hij => SimpleGraph.disjoint_edgeSet.2 (hd i j hij), D, hD.1, hD.2, (isStronglyKConnected_iff D c).1 hD'⟩

/-! ## (H4) The linear bound with an absolute constant -/

/-- **(H4)** There is an absolute constant `C` such that for all `c, l ≥ 1` and all `k ≥ C c l` every finite simple `k`-connected graph has
`l` pairwise edge-disjoint `c`-connected spanning subgraphs. (The proof gives `C = 15`.) -/
theorem packing_absolute_constant : ∃ C : ℕ, ∀ c l k : ℕ, 1 ≤ c → 1 ≤ l → C * c * l ≤ k →
    ∀ (V : Type*) [Finite V] (G : SimpleGraph V), k < Nat.card V →
      (∀ S : Set V, S.ncard < k → ∀ u v : V, u ∉ S → v ∉ S → ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ S) →
      c < Nat.card V ∧ ∃ H : Fin l → G.Subgraph,
        (∀ i, (H i).IsSpanning) ∧
        (∀ i, ∀ S : Set V, S.ncard < c → ∀ u v : V, u ∉ S → v ∉ S →
          ∃ p : (H i).spanningCoe.Walk u v, ∀ w ∈ p.support, w ∉ S) ∧
        Pairwise fun i j => Disjoint (H i).edgeSet (H j).edgeSet := by
  refine ⟨15, fun c l k hc hl hk V _ G hcard hsep => packing G c l k hc hl (lt_of_lt_of_le ?_ hk) hcard hsep⟩
  exact Nat.mul_lt_mul_of_pos_right (by omega) hl

/-! ## (e) Another bound that does not depend on the number of vertices -/

/-- **(e)** Let `c ≥ 2`, `l ≥ 1` and `k ≥ (c² - c + 2) l + 24 c² √l + 54 c²`. Every finite simple `k`-connected graph has `l` pairwise
edge-disjoint `c`-connected spanning subgraphs. (For small `c` and large `l` this is better than (H2): `4 l + …` for `c = 2`.) -/
theorem packing_quadratic {V : Type*} [Finite V] (G : SimpleGraph V) (c l k : ℕ) (hc : 2 ≤ c) (hl : 1 ≤ l)
    (hk : ((c : ℝ) ^ 2 - c + 2) * (l : ℝ) + 24 * (c : ℝ) ^ 2 * √(l : ℝ) + 54 * (c : ℝ) ^ 2 ≤ (k : ℝ))
    (hcard : k < Nat.card V)
    (hsep : ∀ S : Set V, S.ncard < k → ∀ u v : V, u ∉ S → v ∉ S → ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ S) :
    c < Nat.card V ∧ ∃ H : Fin l → G.Subgraph,
      (∀ i, (H i).IsSpanning) ∧
      (∀ i, ∀ S : Set V, S.ncard < c → ∀ u v : V, u ∉ S → v ∉ S →
        ∃ p : (H i).spanningCoe.Walk u v, ∀ w ∈ p.support, w ∉ S) ∧
      Pairwise fun i j => Disjoint (H i).edgeSet (H j).edgeSet := by
  classical
  have := Fintype.ofFinite V
  exact family_conn hl (AllN.packing_linear G hc hk ((isKConnected_iff G k).2 ⟨hcard, hsep⟩))

/-! ## (a) Packing 2-connected spanning subgraphs -/

/-- **(a)** Let `l ≥ 10` and `k ≥ 4 l + 3 log l + 14` (natural logarithm). Every finite simple `k`-connected graph has `l` pairwise
edge-disjoint 2-connected spanning subgraphs. -/
theorem two_connected_packing {V : Type*} [Finite V] (G : SimpleGraph V) (l k : ℕ) (hl : 10 ≤ l)
    (hk : 4 * (l : ℝ) + 3 * Real.log (l : ℝ) + 14 ≤ (k : ℝ))
    (hcard : k < Nat.card V)
    (hsep : ∀ S : Set V, S.ncard < k → ∀ u v : V, u ∉ S → v ∉ S → ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ S) :
    3 ≤ Nat.card V ∧ ∃ H : Fin l → G.Subgraph,
      (∀ i, (H i).IsSpanning) ∧
      (∀ i, (H i).Connected ∧ ∀ v : V, ((H i).deleteVerts {v}).Connected) ∧
      Pairwise fun i j => Disjoint (H i).edgeSet (H j).edgeSet := by
  classical
  have := Fintype.ofFinite V
  have h := Packing.packing_log G hl hk ((isKConnected_iff G k).2 ⟨hcard, hsep⟩)
  have h3 : 3 ≤ Nat.card V := by
    obtain ⟨H, hH, _⟩ := h
    exact ((isKConnected_two_iff _).1 (hH ⟨0, by omega⟩).2).1
  exact ⟨h3, (family_two_iff G l h3).1 h⟩

/-! ## (b) Limits -/

/-- **(b)** For no real numbers `c < 12/5` and `C` does connectivity `k ≥ c l + C` always give `l` edge-disjoint 2-connected spanning
subgraphs: there are `l`, `k` with `k ≥ c l + C` and a finite simple `k`-connected graph that does not have them. -/
theorem no_constant_below_twelve_fifths (c C : ℝ) (hc : c < 12 / 5) :
    ∃ l k : ℕ, c * (l : ℝ) + C ≤ (k : ℝ) ∧ ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      3 ≤ Nat.card V ∧ k < Nat.card V ∧
      (∀ S : Set V, S.ncard < k → ∀ u v : V, u ∉ S → v ∉ S → ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ S) ∧
      ¬ ∃ H : Fin l → G.Subgraph,
        (∀ i, (H i).IsSpanning) ∧
        (∀ i, (H i).Connected ∧ ∀ v : V, ((H i).deleteVerts {v}).Connected) ∧
        Pairwise fun i j => Disjoint (H i).edgeSet (H j).edgeSet := by
  classical
  obtain ⟨l, k, hk, V, hV, G, hG, hn⟩ := LowerBound.no_linear_bound (max c 0) (max C 2) (max_lt hc (by norm_num))
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have h0 : 0 ≤ max c 0 * (l : ℝ) := mul_nonneg (le_max_right _ _) hl0
  have h2 : 2 ≤ k := by
    have : ((2 : ℕ) : ℝ) ≤ k := by push_cast; linarith [le_max_right C 2]
    exact_mod_cast this
  obtain ⟨h4, h5⟩ := (isKConnected_iff G k).1 hG
  have h3 : 3 ≤ Nat.card V := by omega
  refine ⟨l, k, ?_, V, inferInstance, G, h3, h4, h5, fun h => hn ((family_two_iff G l h3).2 h)⟩
  linarith [mul_le_mul_of_nonneg_right (le_max_left c 0) hl0, le_max_left C 2]

/-- **(b), example.** There is a 16-connected simple graph on 648 vertices without 7 pairwise edge-disjoint 2-connected spanning
subgraphs. (It is `LowerBound.blow LowerBound.src LowerBound.tgt 4` for the ladder with one level.) -/
theorem sixteen_connected_without_seven :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), Nat.card V = 648 ∧
      (∀ S : Set V, S.ncard < 16 → ∀ u v : V, u ∉ S → v ∉ S → ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ S) ∧
      ¬ ∃ H : Fin 7 → G.Subgraph,
        (∀ i, (H i).IsSpanning) ∧
        (∀ i, (H i).Connected ∧ ∀ v : V, ((H i).deleteVerts {v}).Connected) ∧
        Pairwise fun i j => Disjoint (H i).edgeSet (H j).edgeSet := by
  classical
  have hc : Nat.card (LowerBound.LV 1 × (LowerBound.LE' 1 × Fin 4)) = 648 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod, LowerBound.card_LV, LowerBound.card_LE, Fintype.card_fin]
  refine ⟨LowerBound.LV 1 × (LowerBound.LE' 1 × Fin 4), inferInstance, LowerBound.blow LowerBound.src LowerBound.tgt 4, hc,
    ((isKConnected_iff _ _).1 (LowerBound.ladder_conn 1 (r := 4) (by norm_num))).2, fun h => ?_⟩
  obtain ⟨H, hH, hd⟩ := (family_two_iff _ 7 (by rw [hc]; norm_num)).2 h
  have := LowerBound.ladder_packing H hH hd
  omega

/-! ## (c) Packing `c`-connected spanning subgraphs -/

/-- **(c)** Let `c ≥ 2`, `l ≥ 1`, `0 < ε ≤ 1` and `k ≥ (2 + ε) c l + (27/ε) c log n + 400 c²/ε²`, where `n` is the number of vertices and
`log` the natural logarithm. Every finite simple `k`-connected graph has `l` pairwise edge-disjoint `c`-connected spanning subgraphs. -/
theorem highly_connected_packing {V : Type*} [Finite V] (G : SimpleGraph V) (c l k : ℕ) (ε : ℝ) (hc : 2 ≤ c) (hl : 1 ≤ l)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hk : (2 + ε) * (c : ℝ) * (l : ℝ) + 27 / ε * (c : ℝ) * Real.log (Nat.card V : ℝ) + 400 * (c : ℝ) ^ 2 / ε ^ 2 ≤ (k : ℝ))
    (hcard : k < Nat.card V)
    (hsep : ∀ S : Set V, S.ncard < k → ∀ u v : V, u ∉ S → v ∉ S → ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ S) :
    c < Nat.card V ∧ ∃ H : Fin l → G.Subgraph,
      (∀ i, (H i).IsSpanning) ∧
      (∀ i, ∀ S : Set V, S.ncard < c → ∀ u v : V, u ∉ S → v ∉ S →
        ∃ p : (H i).spanningCoe.Walk u v, ∀ w ∈ p.support, w ∉ S) ∧
      Pairwise fun i j => Disjoint (H i).edgeSet (H j).edgeSet := by
  classical
  have := Fintype.ofFinite V
  have hG := (isKConnected_iff G k).2 ⟨hcard, hsep⟩
  rw [Nat.card_eq_fintype_card] at hk
  exact family_conn hl (HighConn.packing_highConn_eps G hc hl hε hε1 hk hG)

/-- **(c), explicit version.** Let `c ≥ 2`, `l ≥ 1` and `k ≥ 3 c (l + 5 log n + 52 c)`, `n` the number of vertices, `log` the natural
logarithm. Every finite simple `k`-connected graph has `l` pairwise edge-disjoint `c`-connected spanning subgraphs. -/
theorem highly_connected_packing_three {V : Type*} [Finite V] (G : SimpleGraph V) (c l k : ℕ) (hc : 2 ≤ c) (hl : 1 ≤ l)
    (hk : 3 * (c : ℝ) * ((l : ℝ) + 5 * Real.log (Nat.card V : ℝ) + 52 * (c : ℝ)) ≤ (k : ℝ))
    (hcard : k < Nat.card V)
    (hsep : ∀ S : Set V, S.ncard < k → ∀ u v : V, u ∉ S → v ∉ S → ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ S) :
    c < Nat.card V ∧ ∃ H : Fin l → G.Subgraph,
      (∀ i, (H i).IsSpanning) ∧
      (∀ i, ∀ S : Set V, S.ncard < c → ∀ u v : V, u ∉ S → v ∉ S →
        ∃ p : (H i).spanningCoe.Walk u v, ∀ w ∈ p.support, w ∉ S) ∧
      Pairwise fun i j => Disjoint (H i).edgeSet (H j).edgeSet := by
  classical
  have := Fintype.ofFinite V
  have hG := (isKConnected_iff G k).2 ⟨hcard, hsep⟩
  rw [Nat.card_eq_fintype_card] at hk
  exact family_conn hl (HighConn.packing_highConn_three G hc hl hk hG)

/-! ## (d) The directed counterexample -/

/-- **(d)** For all `k ≥ 3`, `l ≥ 2` there is a finite directed multigraph (vertices `V`, arcs `A`, ends given by `tail` and `head`) with
root `r` such that

* for every nonempty vertex set `S` without `r` and every set `W` of fewer than `k` vertices, disjoint from `S` and without `r`, at least
  `l (k - |W|)` arcs enter `S` from outside `S ∪ W`;
* there are no `l` pairwise disjoint sets of arcs `F i` such that for all these `S`, `W` at least `k - |W|` arcs of `F i` enter `S` from
  outside `S ∪ W`. -/
theorem directed_counterexample (k l : ℕ) (hk : 3 ≤ k) (hl : 2 ≤ l) :
    ∃ (V A : Type) (_ : Fintype V) (_ : Fintype A) (_ : DecidableEq V) (_ : DecidableEq A) (tail head : A → V) (r : V),
      (∀ S W : Finset V, S.Nonempty → r ∉ S → r ∉ W → Disjoint S W → W.card < k →
        l * (k - W.card) ≤ ({a | head a ∈ S ∧ tail a ∉ S ∧ tail a ∉ W} : Finset A).card) ∧
      ¬ ∃ F : Fin l → Finset A, (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
        ∀ i, ∀ S W : Finset V, S.Nonempty → r ∉ S → r ∉ W → Disjoint S W → W.card < k →
          k - W.card ≤ ({a ∈ F i | head a ∈ S ∧ tail a ∉ S ∧ tail a ∉ W} : Finset A).card := by
  by_contra h
  refine node_version_of_edmonds_fails k l hk hl fun V A _ _ _ _ tail head r h1 => ?_
  by_contra h2
  exact h ⟨V, A, inferInstance, inferInstance, inferInstance, inferInstance, tail, head, r, h1, h2⟩

/-- **(d), smallest case.** For `k = 3`, `l = 2` there is an example with 10 vertices and 54 arcs. -/
theorem directed_counterexample_ten :
    ∃ (V A : Type) (_ : Fintype V) (_ : Fintype A) (_ : DecidableEq V) (_ : DecidableEq A) (tail head : A → V) (r : V),
      Fintype.card V = 10 ∧ Fintype.card A = 54 ∧
      (∀ S W : Finset V, S.Nonempty → r ∉ S → r ∉ W → Disjoint S W → W.card < 3 →
        2 * (3 - W.card) ≤ ({a | head a ∈ S ∧ tail a ∉ S ∧ tail a ∉ W} : Finset A).card) ∧
      ¬ ∃ F : Fin 2 → Finset A, (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
        ∀ i, ∀ S W : Finset V, S.Nonempty → r ∉ S → r ∉ W → Disjoint S W → W.card < 3 →
          3 - W.card ≤ ({a ∈ F i | head a ∈ S ∧ tail a ∉ S ∧ tail a ∉ W} : Finset A).card := by
  obtain ⟨V, A, i1, i2, i3, i4, tail, head, r, hV, hA, h1, h2⟩ := ten_vertex_counterexample
  refine ⟨V, A, i1, i2, i3, i4, tail, head, r, hV, hA, h1, ?_⟩
  rintro ⟨F, hd, hF⟩
  exact h2 ⟨F, hd, fun i S W a b c d e => by simpa [DirectedPacking.enter] using hF i S W a b c d e⟩

end Statements
