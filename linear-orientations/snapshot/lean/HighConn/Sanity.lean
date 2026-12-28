import HighConn.Main

/-!
# Sanity checks

`Packing.IsKConnected` is the textbook notion of `k`-connectivity, the hypotheses of the theorems are satisfiable for all values of the
parameters, the conclusion is a real restriction (it forces minimum degree `≥ c l`), and the main corollary is restated with notions of
Mathlib only.
-/

open Finset Packing

namespace HighConn

/-! ## The definition -/

section Definition
variable {V : Type*}

/-- `S` separates `G` if there are two vertices outside `S` such that every walk between them meets `S`. -/
def Separates (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ u v, u ∉ S ∧ v ∉ S ∧ ∀ p : G.Walk u v, ∃ w ∈ p.support, w ∈ S

/-- Textbook definition (Diestel, 1.4): `|G| > k` and no set of fewer than `k` vertices separates `G`. -/
def TextbookKConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Nat.card V ∧ ∀ S : Set V, S.ncard < k → ¬ Separates G S

theorem san_reachable_induce_iff (G : SimpleGraph V) (S : Set V) {u v : V} (hu : u ∉ S) (hv : v ∉ S) :
    (G.induce {x | x ∉ S}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ ↔ ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ S := by
  constructor
  · rintro ⟨p⟩
    refine ⟨p.map (SimpleGraph.Embedding.induce {x | x ∉ S}).toHom, fun w hw => ?_⟩
    have hw' := hw
    erw [SimpleGraph.Walk.support_map, List.mem_map] at hw'
    obtain ⟨x, _, rfl⟩ := hw'
    exact x.2
  · rintro ⟨p, hp⟩
    exact ⟨p.induce {x | x ∉ S} hp⟩

/-- `IsKConnected` is the textbook notion. -/
theorem isKConnected_iff_textbook [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    IsKConnected G k ↔ TextbookKConnected G k := by
  classical
  unfold IsKConnected TextbookKConnected
  rw [Nat.card_eq_fintype_card]
  refine and_congr_right fun hk => ⟨fun h S hS => ?_, fun h W hW => ?_⟩
  · rintro ⟨u, v, hu, hv, hp⟩
    have hc := h S.toFinset (by rwa [← Set.ncard_eq_toFinset_card'])
    have he : {x | x ∉ S.toFinset} = {x | x ∉ S} := by ext x; simp
    rw [he] at hc
    obtain ⟨p, hp'⟩ := (san_reachable_induce_iff G S hu hv).1 (hc.preconnected ⟨u, hu⟩ ⟨v, hv⟩)
    obtain ⟨w, hw, hwS⟩ := hp p
    exact hp' w hw hwS
  · obtain ⟨x, hx⟩ : ∃ x, x ∉ W := by
      by_contra hc
      push Not at hc
      rw [Finset.eq_univ_of_forall hc, Finset.card_univ] at hW
      omega
    have : Nonempty {x | x ∉ W} := ⟨⟨x, hx⟩⟩
    refine SimpleGraph.Connected.mk ?_
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    by_contra hr
    refine h (W : Set V) (by rwa [Set.ncard_coe_finset]) ⟨u, v, hu, hv, fun p => ?_⟩
    by_contra hno
    push Not at hno
    exact hr ((san_reachable_induce_iff G (W : Set V) hu hv).2 ⟨p, hno⟩)

/-- 1-connected means connected with at least two vertices. -/
theorem isKConnected_one_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsKConnected G 1 ↔ 2 ≤ Fintype.card V ∧ G.Connected := by
  have he : {x : V | x ∉ (∅ : Finset V)} = Set.univ := by ext; simp
  constructor
  · rintro ⟨h, h'⟩
    have := h' ∅ (by simp)
    rw [he] at this
    exact ⟨h, G.induceUnivIso.connected_iff.1 this⟩
  · rintro ⟨h, hc⟩
    refine ⟨h, fun W hW => ?_⟩
    obtain rfl := Finset.card_eq_zero.1 (Nat.lt_one_iff.1 hW)
    rw [he]
    exact G.induceUnivIso.connected_iff.2 hc

/-- The cut form `CC` used in the proof, on the whole vertex set, is the textbook notion too. -/
theorem cc_univ_iff_textbook [Fintype V] [DecidableEq V] {c : ℕ} (hc : 1 ≤ c) (H : SimpleGraph V) :
    CC c H univ ↔ TextbookKConnected H c :=
  (cc_univ_iff hc H).trans (isKConnected_iff_textbook H c)

/-- `Disjoint` for simple graphs on the same vertex set means "no common edge". -/
theorem disjoint_iff_no_common_edge (H K : SimpleGraph V) :
    Disjoint H K ↔ ∀ e : Sym2 V, ¬ (e ∈ H.edgeSet ∧ e ∈ K.edgeSet) := by
  rw [← SimpleGraph.disjoint_edgeSet, Set.disjoint_left]
  exact ⟨fun h e he => h he.1 he.2, fun h e h1 h2 => h e ⟨h1, h2⟩⟩

end Definition

/-! ## The hypotheses are satisfiable -/

section Satisfiable

/-- Complete graphs are as connected as their size permits. -/
theorem top_isKConnected {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (hk : k < Fintype.card V) :
    IsKConnected (⊤ : SimpleGraph V) k := by
  refine ⟨hk, fun W hW => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, x ∉ W := by
    by_contra hc
    push Not at hc
    rw [Finset.eq_univ_of_forall hc, Finset.card_univ] at hW
    omega
  have : Nonempty {v | v ∉ W} := ⟨⟨x, hx⟩⟩
  rw [SimpleGraph.induce_top]
  exact SimpleGraph.connected_top

/-- `K_{k+1}` is `k`-connected and not `(k+1)`-connected. -/
theorem complete_k_add_one (k : ℕ) : IsKConnected (⊤ : SimpleGraph (Fin (k + 1))) k ∧
    ¬ IsKConnected (⊤ : SimpleGraph (Fin (k + 1))) (k + 1) :=
  ⟨top_isKConnected (by simp), fun h => by simpa using h.1⟩

theorem san_log_growth (A : ℝ) {B : ℝ} (hB : 0 ≤ B) : ∃ k : ℕ, A + B * Real.log ((k : ℝ) + 1) ≤ k := by
  have h1 := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / (2 * (B + 1)) by positivity)
  obtain ⟨x, hx⟩ := Filter.eventually_atTop.1 h1
  obtain ⟨k, hk⟩ := exists_nat_ge (max x (2 * |A| + 2))
  have hk1 : x ≤ (k : ℝ) + 1 := by linarith [le_max_left x (2 * |A| + 2)]
  have hk2 : 2 * |A| + 2 ≤ (k : ℝ) := (le_max_right _ _).trans hk
  have h2 := hx _ hk1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h0 : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
  rw [id, Real.norm_of_nonneg h0, Real.norm_of_nonneg (by linarith), one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h2
  refine ⟨k, ?_⟩
  linarith [le_abs_self A]

/-- For all `c`, `l`, `ε` the hypotheses of `packing_highConn_eps` hold for some complete graph. -/
theorem hypotheses_satisfiable (c l : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ,
    (2 + ε) * c * l + 27 / ε * c * Real.log (Fintype.card (Fin (k + 1))) + 400 * c ^ 2 / ε ^ 2 ≤ (k : ℝ) ∧
      IsKConnected (⊤ : SimpleGraph (Fin (k + 1))) k := by
  obtain ⟨k, hk⟩ := san_log_growth ((2 + ε) * c * l + 400 * c ^ 2 / ε ^ 2) (B := 27 / ε * c) (by positivity)
  refine ⟨k, ?_, (complete_k_add_one k).1⟩
  rw [Fintype.card_fin]
  push_cast
  linarith

/-- A concrete instance: `K_16384` has 1000 edge-disjoint 3-connected spanning subgraphs by `packing_highConn_three`. -/
theorem example_complete : ∃ H : Fin 1000 → SimpleGraph (Fin 16384), (∀ i, H i ≤ ⊤ ∧ IsKConnected (H i) 3) ∧
    ∀ i j, i ≠ j → Disjoint (H i) (H j) := by
  refine packing_highConn_three (k := 16383) ⊤ (by norm_num) (by norm_num) ?_ (top_isKConnected (by simp))
  have h2 : Real.log ((Fintype.card (Fin 16384) : ℕ) : ℝ) = 14 * Real.log 2 := by
    rw [Fintype.card_fin, show ((16384 : ℕ) : ℝ) = 2 ^ 14 by norm_num, Real.log_pow]; norm_num
  rw [h2]
  have := Real.log_two_lt_d9
  push_cast
  linarith

end Satisfiable

/-! ## The conclusion is a real restriction -/

section Conclusion
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `l` edge-disjoint `c`-connected spanning subgraphs force all degrees to be at least `c l`. So `k ≥ c l` is necessary in general. -/
theorem mul_le_degree {G : SimpleGraph V} [DecidableRel G.Adj] {c l : ℕ} (H : Fin l → SimpleGraph V)
    (h : ∀ i, H i ≤ G ∧ IsKConnected (H i) c) (hd : ∀ i j, i ≠ j → Disjoint (H i) (H j)) (v : V) : c * l ≤ G.degree v := by
  classical
  calc c * l = ∑ _i : Fin l, c := by simp [mul_comm]
    _ ≤ ∑ i, ((H i).neighborFinset v).card := sum_le_sum fun i _ => by
      have := (h i).2.le_degree v
      rwa [← SimpleGraph.neighborFinset_eq_filter] at this
    _ = (univ.biUnion fun i => (H i).neighborFinset v).card := by
      refine (card_biUnion fun i _ j _ hij => ?_).symm
      refine Finset.disjoint_left.2 fun w h1 h2 => ?_
      rw [SimpleGraph.mem_neighborFinset] at h1 h2
      exact (hd i j hij).le_bot ⟨h1, h2⟩
    _ ≤ G.degree v := by
      refine card_le_card fun w hw => ?_
      simp only [mem_biUnion, mem_univ, true_and, SimpleGraph.mem_neighborFinset] at hw ⊢
      obtain ⟨i, hi⟩ := hw
      exact (h i).1 hi

/-- For `l c > k` the conclusion fails for the `k`-connected graph `K_{k+1}`. -/
theorem conclusion_fails_for_complete {c l k : ℕ} (hk : k < c * l) : ¬ ∃ H : Fin l → SimpleGraph (Fin (k + 1)),
    (∀ i, H i ≤ ⊤ ∧ IsKConnected (H i) c) ∧ ∀ i j, i ≠ j → Disjoint (H i) (H j) := by
  rintro ⟨H, h, hd⟩
  have := mul_le_degree H h hd 0
  rw [SimpleGraph.complete_graph_degree, Fintype.card_fin] at this
  omega

end Conclusion

/-! ## The corollary with notions of Mathlib only -/

/-- **`packing_highConn_eps` in Mathlib notions only.** `V` is any finite type, `k`-connectivity and `c`-connectivity are spelled out with
walks avoiding small sets, and the `l` subgraphs are spanning `Subgraph`s of `G` with pairwise disjoint edge sets. -/
theorem corollary_mathlib_only {V : Type*} [Finite V] (G : SimpleGraph V) (c l k : ℕ) (ε : ℝ) (hc : 2 ≤ c) (hl : 1 ≤ l)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hk : (2 + ε) * c * l + 27 / ε * c * Real.log (Nat.card V) + 400 * c ^ 2 / ε ^ 2 ≤ (k : ℝ))
    (hcard : k < Nat.card V)
    (hsep : ∀ S : Set V, S.ncard < k → ∀ u v : V, u ∉ S → v ∉ S → ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ S) :
    c < Nat.card V ∧ ∃ H : Fin l → G.Subgraph,
      (∀ i, (H i).IsSpanning) ∧
      (∀ i, ∀ S : Set V, S.ncard < c → ∀ u v : V, u ∉ S → v ∉ S →
        ∃ p : (H i).spanningCoe.Walk u v, ∀ w ∈ p.support, w ∉ S) ∧
      Pairwise fun i j => Disjoint (H i).edgeSet (H j).edgeSet := by
  classical
  have := Fintype.ofFinite V
  have hG : IsKConnected G k := by
    rw [isKConnected_iff_textbook]
    refine ⟨hcard, fun S hS => ?_⟩
    rintro ⟨u, v, hu, hv, hp⟩
    obtain ⟨p, hp'⟩ := hsep S hS u v hu hv
    obtain ⟨w, hw, hwS⟩ := hp p
    exact hp' w hw hwS
  rw [Nat.card_eq_fintype_card] at hk
  obtain ⟨H, hH, hd⟩ := packing_highConn_eps G hc hl hε hε1 hk hG
  refine ⟨((isKConnected_iff_textbook _ _).1 (hH ⟨0, hl⟩).2).1, fun i => SimpleGraph.toSubgraph (H i) (hH i).1,
    fun i => SimpleGraph.toSubgraph.isSpanning _ _, fun i S hS u v hu hv => ?_, ?_⟩
  · have h := ((isKConnected_iff_textbook _ _).1 (hH i).2).2 S hS
    unfold Separates at h
    push Not at h
    exact h u v hu hv
  · intro i j hij
    exact SimpleGraph.disjoint_edgeSet.2 (hd i j hij)

end HighConn
