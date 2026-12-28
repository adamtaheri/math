import Lin.Pack
import HighConn.Basic

/-! # The linear bound for packing -/

open Finset Packing

namespace Lin

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 2.** A base with all indegrees at most `κ+3`, where `κ > 5(c-1)`, is `c`-connected. -/
theorem base_connected {G : SimpleGraph V} {c κ : ℕ} (hc : 1 ≤ c) (hκ : 5 * (c - 1) < κ) (hn : c < Fintype.card V) {F : Finset (V × V)}
    (hF : IsBase G κ F) (hin : ∀ h, (F.filter (·.2 = h)).card ≤ κ + 3) :
    IsKConnected (SimpleGraph.fromRel fun u v => (u, v) ∈ F) c := by
  classical
  rw [← HighConn.cc_univ_iff hc]
  by_contra hcon
  obtain ⟨A, B, W, hA, hB, hAB, hAW, hBW, hU, hno, hW⟩ := HighConn.bas_not_cc (by rw [card_univ]; omega) hcon
  have hcardV := HighConn.bas_card3 hAB hAW hBW hU
  rw [card_univ] at hcardV
  have hmem : ∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ W := fun x => by
    have : x ∈ A ∪ B ∪ W := hU ▸ mem_univ x
    simpa [or_assoc] using this
  have hno' : ∀ a ∈ A, ∀ b ∈ B, (a, b) ∉ F ∧ (b, a) ∉ F := fun a ha b hb => by
    have hne : a ≠ b := fun h => disjoint_left.1 hAB ha (h ▸ hb)
    have := hno a ha b hb
    rw [SimpleGraph.fromRel_adj] at this
    exact ⟨fun h => this ⟨hne, Or.inl h⟩, fun h => this ⟨hne, Or.inr h⟩⟩
  have hsub : F ⊆ (F.filter (Ind A W) ∪ F.filter (Ind B W)) ∪ W.biUnion fun h => F.filter (·.2 = h) := fun a ha => by
    obtain ⟨t, h⟩ := a
    simp only [mem_union, mem_filter, mem_biUnion, Ind, ha, true_and]
    rcases hmem h with h1 | h1 | h1
    · refine Or.inl (Or.inl ⟨h1, ?_⟩)
      rcases hmem t with h2 | h2 | h2
      · exact Or.inl h2
      · exact absurd ha (hno' h h1 t h2).2
      · exact Or.inr h2
    · refine Or.inl (Or.inr ⟨h1, ?_⟩)
      rcases hmem t with h2 | h2 | h2
      · exact absurd ha (hno' t h2 h h1).1
      · exact Or.inl h2
      · exact Or.inr h2
    · exact Or.inr ⟨h, h1, rfl⟩
  have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_biUnion_le))
  have h2 : ∑ h ∈ W, (F.filter (·.2 = h)).card ≤ W.card * (κ + 3) := by
    simpa using sum_le_card_nsmul W (fun h => (F.filter (·.2 = h)).card) (κ + 3) fun h _ => hin h
  have h3 := hF.count A W hA hAW
  have h4 := hF.count B W hB hBW
  have h5 := hF.card
  unfold bf at h3 h4
  rw [hcardV] at h5
  have h6 : (F.card : ℤ) ≤ (F.filter (Ind A W)).card + (F.filter (Ind B W)).card + W.card * (κ + 3) := by
    exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
  push_cast at h5
  have h7 : (κ : ℤ) ≤ 5 * W.card := by nlinarith
  omega

/-- **Main theorem, different connectivities.** -/
theorem packing_linear_multi (G : SimpleGraph V) {l k : ℕ} (c : Fin l → ℕ) (hc : ∀ i, 1 ≤ c i) (hk : ∑ i, (15 * c i - 12) < k)
    (hG : IsKConnected G k) :
    ∃ H : Fin l → SimpleGraph V, (∀ i, H i ≤ G ∧ IsKConnected (H i) (c i)) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j) := by
  classical
  have hsum : 3 * ∑ i, (5 * c i - 4) < k := by
    rw [mul_sum]
    refine lt_of_le_of_lt (sum_le_sum fun i _ => ?_) hk
    omega
  obtain ⟨B, hB, hin, hd⟩ := exists_bases (fun i => 5 * c i - 4) (fun i => by have := hc i; omega) hsum hG (fun _ _ => 0)
    (fun _ _ => Nat.zero_le _) (fun _ => by simp)
  refine ⟨fun i => SimpleGraph.fromRel fun u v => (u, v) ∈ B i, fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩
  · intro u v huv
    rw [SimpleGraph.fromRel_adj] at huv
    rcases huv.2 with h | h
    · exact (hB i).adj _ h
    · exact ((hB i).adj _ h).symm
  · refine base_connected (κ := 5 * c i - 4) (hc i) (by have := hc i; omega) ?_ (hB i) fun h => hin i h
    have h1 : 15 * c i - 12 ≤ ∑ i, (15 * c i - 12) :=
      single_le_sum (f := fun i => 15 * c i - 12) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have h2 := hc i
    have h3 := hG.1
    omega
  · rw [SimpleGraph.disjoint_left]
    intro u v h h'
    rw [SimpleGraph.fromRel_adj] at h h'
    rcases h.2 with h | h <;> rcases h'.2 with h' | h'
    · exact (hd i j hij _ h).1 h'
    · exact (hd i j hij _ h).2 h'
    · exact (hd i j hij _ h).2 h'
    · exact (hd i j hij _ h).1 h'

/-- **Main theorem.** A `k`-connected graph with `k > (15c - 12) l` has `l` edge-disjoint `c`-connected spanning subgraphs. -/
theorem packing_linear (G : SimpleGraph V) {c l k : ℕ} (hc : 1 ≤ c) (hk : (15 * c - 12) * l < k) (hG : IsKConnected G k) :
    ∃ H : Fin l → SimpleGraph V, (∀ i, H i ≤ G ∧ IsKConnected (H i) c) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j) := by
  refine packing_linear_multi G (fun _ => c) (fun _ => hc) ?_ hG
  simpa [mul_comm] using hk

omit [DecidableEq V] in
/-- `c`-connectivity is monotone in the graph. -/
theorem isKConnected_mono {H H' : SimpleGraph V} {c : ℕ} (h : H ≤ H') (hH : IsKConnected H c) : IsKConnected H' c :=
  ⟨hH.1, fun W hW => (hH.2 W hW).mono fun _ _ hab => h hab⟩

/-- **Spanning trees with highly connected complement.** For `c ≥ 1` and `k ≥ 15c - 8` every `k`-connected graph has a spanning tree
whose edges can be deleted so that the remaining graph is `c`-connected. -/
theorem tree_linear (G : SimpleGraph V) {c k : ℕ} (hc : 1 ≤ c) (hk : 15 * c - 8 ≤ k) (hG : IsKConnected G k) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ IsKConnected (G.deleteEdges T.edgeSet) c := by
  obtain ⟨H, hH, hd⟩ := packing_linear_multi G (l := 2) ![c, 1] (fun i => by fin_cases i <;> simp [hc])
    (by simp [Fin.sum_univ_two]; omega) hG
  have h1 : (H 1).Connected := by
    have h := (hH 1).2.2 ∅ (by simp)
    have hs : {v : V | v ∉ (∅ : Finset V)} = Set.univ := by ext; simp
    rw [hs] at h
    exact (SimpleGraph.induceUnivIso (H 1)).connected_iff.1 h
  obtain ⟨T, hT, hT'⟩ := h1.exists_isTree_le
  refine ⟨T, hT.trans (hH 1).1, hT', isKConnected_mono (fun u v huv => ?_) (by simpa using (hH 0).2)⟩
  rw [SimpleGraph.deleteEdges_adj]
  exact ⟨(hH 0).1 huv, fun h => SimpleGraph.disjoint_left.1 (hd 0 1 (by decide)) u v huv (hT h)⟩

end Lin
