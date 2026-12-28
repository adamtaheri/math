import Packing
import HighConn
import Lin

/-!
# Translation

The definitions used in the proofs (`Packing.IsKConnected`, `Lin.IsStronglyKConnected`) are equivalent to the spelled-out conditions
that occur in `Statements.lean`. Nothing in this file is needed to read the statements.
-/

open Finset

namespace Statements

/-! ## Translation between `Packing.IsKConnected` and the spelled-out conditions -/

section Translation
variable {V : Type*}

theorem isKConnected_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Packing.IsKConnected G k ↔
    k < Nat.card V ∧ ∀ S : Set V, S.ncard < k → ∀ u v : V, u ∉ S → v ∉ S → ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ S := by
  rw [HighConn.isKConnected_iff_textbook, HighConn.TextbookKConnected]
  refine and_congr_right fun _ => forall_congr' fun S => forall_congr' fun _ => ?_
  unfold HighConn.Separates
  push Not
  exact Iff.rfl

theorem isKConnected_two_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Packing.IsKConnected G 2 ↔ 3 ≤ Nat.card V ∧ G.Connected ∧ ∀ v, (G.induce {x | x ≠ v}).Connected := by
  rw [Nat.card_eq_fintype_card]
  constructor
  · rintro ⟨h3, h⟩
    refine ⟨h3, ?_, fun v => ?_⟩
    · have := h ∅ (by simp)
      have he : {x : V | x ∉ (∅ : Finset V)} = Set.univ := by ext; simp
      rw [he] at this
      exact G.induceUnivIso.connected_iff.1 this
    · have := h {v} (by simp)
      have he : {x : V | x ∉ ({v} : Finset V)} = {x | x ≠ v} := by ext; simp
      rwa [he] at this
  · rintro ⟨h3, hc, h⟩
    refine ⟨h3, fun W hW => ?_⟩
    have : Nonempty V := hc.nonempty
    rcases Finset.card_le_one_iff_subset_singleton.1 (Nat.lt_succ_iff.1 hW) with ⟨v, hv⟩
    rcases Finset.subset_singleton_iff.1 hv with rfl | rfl
    · have he : {x : V | x ∉ (∅ : Finset V)} = Set.univ := by ext; simp
      rw [he]
      exact G.induceUnivIso.connected_iff.2 hc
    · have he : {x : V | x ∉ ({v} : Finset V)} = {x | x ≠ v} := by ext; simp
      rw [he]
      exact h v

/-- A spanning subgraph is connected iff the graph it defines on `V` is. -/
theorem connected_iff {G : SimpleGraph V} {K : G.Subgraph} (hs : K.IsSpanning) : K.Connected ↔ K.spanningCoe.Connected := by
  rw [SimpleGraph.Subgraph.connected_iff']
  exact (K.spanningCoeEquivCoeOfSpanning hs).connected_iff.symm

/-- The same after deleting a vertex. -/
theorem deleteVerts_connected_iff {G : SimpleGraph V} {K : G.Subgraph} (hs : K.IsSpanning) (v : V) :
    (K.deleteVerts {v}).Connected ↔ (K.spanningCoe.induce {x | x ≠ v}).Connected := by
  rw [SimpleGraph.Subgraph.connected_iff']
  constructor
  · intro h
    refine h.map ⟨fun x => ⟨x.1, x.2.2⟩, fun {x y} hxy => ?_⟩ ?_
    · have hxy' : (K.deleteVerts {v}).Adj x.1 y.1 := hxy
      rw [SimpleGraph.Subgraph.deleteVerts_adj] at hxy'
      exact hxy'.2.2.2.2
    · rintro ⟨x, hx⟩; exact ⟨⟨x, hs x, hx⟩, rfl⟩
  · intro h
    refine h.map ⟨fun x => ⟨x.1, hs x.1, x.2⟩, fun {x y} hxy => ?_⟩ ?_
    · have hxy' : K.Adj x.1 y.1 := hxy
      change (K.deleteVerts {v}).Adj x.1 y.1
      rw [SimpleGraph.Subgraph.deleteVerts_adj]
      exact ⟨hs _, x.2, hs _, y.2, hxy'⟩
    · rintro ⟨x, _, hx⟩; exact ⟨⟨x, hx⟩, rfl⟩

/-- The two ways to say "`l` edge-disjoint 2-connected spanning subgraphs" agree on at least three vertices. -/
theorem family_two_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (l : ℕ) (h3 : 3 ≤ Nat.card V) :
    (∃ H : Fin l → SimpleGraph V, (∀ i, H i ≤ G ∧ Packing.IsKConnected (H i) 2) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j)) ↔
    ∃ H : Fin l → G.Subgraph, (∀ i, (H i).IsSpanning) ∧ (∀ i, (H i).Connected ∧ ∀ v : V, ((H i).deleteVerts {v}).Connected) ∧
      Pairwise fun i j => Disjoint (H i).edgeSet (H j).edgeSet := by
  constructor
  · rintro ⟨H, hH, hd⟩
    have hs : ∀ i, (SimpleGraph.toSubgraph (H i) (hH i).1).IsSpanning := fun i => SimpleGraph.toSubgraph.isSpanning _ _
    refine ⟨fun i => SimpleGraph.toSubgraph (H i) (hH i).1, hs, fun i => ?_, fun i j hij => SimpleGraph.disjoint_edgeSet.2 (hd i j hij)⟩
    obtain ⟨_, hc, hv⟩ := (isKConnected_two_iff _).1 (hH i).2
    exact ⟨(connected_iff (hs i)).2 hc, fun v => (deleteVerts_connected_iff (hs i) v).2 (hv v)⟩
  · rintro ⟨H, hs, hc, hd⟩
    refine ⟨fun i => (H i).spanningCoe, fun i => ⟨(H i).spanningCoe_le, (isKConnected_two_iff _).2
      ⟨h3, (connected_iff (hs i)).1 (hc i).1, fun v => (deleteVerts_connected_iff (hs i) v).1 ((hc i).2 v)⟩⟩, fun i j hij => ?_⟩
    rw [← SimpleGraph.disjoint_edgeSet]
    simpa using hd hij

/-- From a family of `c`-connected graphs to spanning subgraphs with the condition spelled out. -/
theorem family_conn [Fintype V] [DecidableEq V] {G : SimpleGraph V} {c l : ℕ} (hl : 1 ≤ l)
    (h : ∃ H : Fin l → SimpleGraph V, (∀ i, H i ≤ G ∧ Packing.IsKConnected (H i) c) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j)) :
    c < Nat.card V ∧ ∃ H : Fin l → G.Subgraph, (∀ i, (H i).IsSpanning) ∧
      (∀ i, ∀ S : Set V, S.ncard < c → ∀ u v : V, u ∉ S → v ∉ S →
        ∃ p : (H i).spanningCoe.Walk u v, ∀ w ∈ p.support, w ∉ S) ∧
      Pairwise fun i j => Disjoint (H i).edgeSet (H j).edgeSet := by
  obtain ⟨H, hH, hd⟩ := h
  exact ⟨((isKConnected_iff _ _).1 (hH ⟨0, hl⟩).2).1, fun i => SimpleGraph.toSubgraph (H i) (hH i).1,
    fun i => SimpleGraph.toSubgraph.isSpanning _ _, fun i => ((isKConnected_iff _ _).1 (hH i).2).2,
    fun i j hij => SimpleGraph.disjoint_edgeSet.2 (hd i j hij)⟩

end Translation

/-! ## Directed walks -/

section Walks
variable {V : Type*}

/-- Reachability gives a directed walk, written as a sequence `w 0, …, w n`, all of whose vertices lie outside the deleted set. -/
theorem exists_walk {D : V → V → Prop} {S : Set V} {u v : V} (hu : u ∉ S)
    (h : Relation.ReflTransGen (fun a b => D a b ∧ a ∉ S ∧ b ∉ S) u v) :
    ∃ (n : ℕ) (w : ℕ → V), w 0 = u ∧ w n = v ∧ (∀ i ≤ n, w i ∉ S) ∧ ∀ i < n, D (w i) (w (i + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => u, rfl, rfl, fun _ _ => hu, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @tail b x _ hbx ih =>
    obtain ⟨n, w, h0, hn, hS, hD⟩ := ih
    refine ⟨n + 1, fun i => if i ≤ n then w i else x, by simpa using h0, by simp, fun i _ => ?_, fun i hi => ?_⟩
    · by_cases h : i ≤ n
      · simpa [h] using hS i h
      · simpa [h] using hbx.2.2
    · by_cases h : i + 1 ≤ n
      · simpa [h, (Nat.le_succ i).trans h] using hD i h
      · obtain rfl : i = n := by omega
        simpa [hn] using hbx.1

/-- The converse, so nothing is lost or gained by the translation. -/
theorem reflTransGen_of_walk {D : V → V → Prop} {S : Set V} {u v : V}
    (h : ∃ (n : ℕ) (w : ℕ → V), w 0 = u ∧ w n = v ∧ (∀ i ≤ n, w i ∉ S) ∧ ∀ i < n, D (w i) (w (i + 1))) :
    Relation.ReflTransGen (fun a b => D a b ∧ a ∉ S ∧ b ∉ S) u v := by
  obtain ⟨n, w, rfl, rfl, hS, hD⟩ := h
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    exact (ih (fun i hi => hS i (by omega)) fun i hi => hD i (by omega)).tail ⟨hD n (by omega), hS n (by omega), hS (n + 1) le_rfl⟩

/-- `Lin.IsStronglyKConnected` with everything spelled out. -/
theorem isStronglyKConnected_iff [Fintype V] [DecidableEq V] (D : V → V → Prop) (c : ℕ) : Lin.IsStronglyKConnected D c ↔
    c < Nat.card V ∧ ∀ S : Set V, S.ncard < c → ∀ u v : V, u ∉ S → v ∉ S →
      ∃ (n : ℕ) (w : ℕ → V), w 0 = u ∧ w n = v ∧ (∀ i ≤ n, w i ∉ S) ∧ ∀ i < n, D (w i) (w (i + 1)) := by
  rw [Lin.IsStronglyKConnected, Nat.card_eq_fintype_card]
  refine and_congr_right fun _ => ⟨fun h S hS u v hu hv => ?_, fun h W hW u v hu hv => ?_⟩
  · classical
    refine exists_walk hu ?_
    simpa using h S.toFinset (by rwa [← Set.ncard_eq_toFinset_card']) u v (by simpa using hu) (by simpa using hv)
  · simpa using reflTransGen_of_walk (h (W : Set V) (by rwa [Set.ncard_coe_finset]) u v (by simpa using hu) (by simpa using hv))

end Walks

end Statements
