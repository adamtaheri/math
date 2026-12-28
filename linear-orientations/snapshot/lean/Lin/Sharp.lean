import Lin.Main
import Lin.Orient
import Lin.GenRound

/-! # Sharper constants: trees, asymmetric packings and highly connected orientations -/

open Finset Packing

namespace Lin

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A base of the count matroid `N_κ` inside `G`; both orientations of an edge may be used. -/
structure IsCountBase (G : SimpleGraph V) (κ : ℕ) (F : Finset (V × V)) : Prop where
  adj : ∀ a ∈ F, G.Adj a.1 a.2
  count : ∀ S W : Finset V, S.Nonempty → Disjoint S W → ((F.filter (Ind S W)).card : ℤ) ≤ bf κ S W
  card : (F.card : ℤ) = κ * ((Fintype.card V : ℤ) - 1)

/-- **Edge-disjoint bases, general form.** The classes `i : ι` are collected in groups `grp i : J`; the classes of one group have common
rows. A class with `ex i` uses no edge in both directions. -/
theorem exists_bases_gen {G : SimpleGraph V} {k : ℕ} {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    (κ : ι → ℕ) (hκ : ∀ i, 1 ≤ κ i) (hk0 : 0 < k) (hk2 : ∀ i, 2 * κ i ≤ k) (hG : IsKConnected G k)
    (r : ι → V → ℕ) (hr1 : ∀ i v, r i v ≤ 1) (hr : ∀ i, ∑ v, r i v ≤ κ i)
    (grp : ι → J) (ex : ι → Prop) (α : J → ℝ) (a : J → ℕ) (lam : ℝ) (hα0 : ∀ j, 0 < α j) (hα1 : ∀ j, α j ≤ 1)
    (hαa : ∀ j, α j < 1 → 1 < (1 - α j) * (a j + 1)) (hlam : lam < 1)
    (hne : ∀ i j, i ≠ j → lam + 1 ≤ α (grp i) + α (grp j)) (hex : ∀ i, ex i → lam + 1 ≤ α (grp i) + α (grp i))
    (hload : 2 * ∑ i, α (grp i) * κ i ≤ lam * k) :
    ∃ B : ι → Finset (V × V), (∀ i, IsCountBase G (κ i) (B i)) ∧ (∀ i, ex i → ∀ e ∈ B i, e.swap ∉ B i) ∧
      (∀ j, α j < 1 → ∀ h, ∑ i ∈ univ.filter (grp · = j), (((B i).filter (·.2 = h)).card + r i h) ≤
        ∑ i ∈ univ.filter (grp · = j), κ i + a j) ∧
      ∀ i j, i ≠ j → ∀ e ∈ B i, e ∉ B j ∧ e.swap ∉ B j := by
  classical
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  choose z hz0 hzk hzG hzs hzc hzr using fun i => exists_frac (hκ i) (hk2 i) hG (r i) (hr1 i) (hr i)
  let Y := {a : V × V // G.Adj a.1 a.2}
  choose ρ hρ1 hρ2 hρ3 using fun i => count_matroid (V := V) (Z := Y) (fun a => a.1) (hκ i) le_rfl
  have hVne : (univ : Finset V).Nonempty := card_pos.1 (by rw [card_univ]; have := hG.1; omega)
  have hz1 : ∀ i a, z i a ≤ 1 := fun i a => (hzk i a).trans (by
    rw [div_le_one hkR]; have := hk2 i; exact_mod_cast (show κ i ≤ k by omega))
  have hrank : ∀ i (A : Finset Y), ∑ a ∈ A, z i a.1 ≤ (ρ i).r A := fun i A => by
    obtain ⟨P, hP, hA⟩ := hρ2 i A
    refine sum_le_rank (κ := κ i) (fun a : Y => a.1) (ρ i) (fun a => z i a.1) (fun a => hz0 i _) (fun a => hz1 i _) ?_ A P hP
      (by simpa using hA)
    intro S W hS hSW
    rw [sum_arcs (z i) (hzG i) (Ind S W)]
    convert hzc i S W hS hSW
  have htot : ∀ i, ∑ a : Y, z i a.1 = κ i * ((Fintype.card V : ℝ) - 1) := fun i => by
    rw [← hzs i]
    simpa using sum_arcs (z i) (hzG i) (fun _ => True)
  have hr : ∀ i, (ρ i).r univ = κ i * ((Fintype.card V : ℤ) - 1) := fun i => by
    refine le_antisymm ?_ ?_
    · have := hρ3 i univ univ ∅ hVne (disjoint_empty_right _) (fun a _ => by simp [Ind])
      simpa [bf] using this
    · have := hrank i univ
      rw [htot i] at this
      exact_mod_cast this
  have hrκ : ∀ i h, r i h ≤ κ i := fun i h => (hr1 i h).trans (hκ i)
  obtain ⟨B, hB1, hB2, hB3, hB4⟩ := rounding_gen (Z := Y × ι) (P := Sym2 V) (Q := V × J) (sumRank ρ) (fun e => s(e.1.1.1, e.1.1.2))
    (fun e => (e.1.1.2, grp e.2)) (fun e => ((if ex e.2 then some e.1 else none : Option Y), e.2)) (fun q => α q.2) (fun q => a q.2) lam
    (fun q => hα0 _) (fun q => hα1 _) (fun q => hαa _) hlam
    (fun g g' _ hcl => by
      obtain ⟨y, i⟩ := g
      obtain ⟨y', i'⟩ := g'
      by_cases hii : i = i'
      · subst hii
        by_cases h : ex i
        · exact hex i h
        · simp [h] at hcl
      · exact hne i i' hii)
    (fun q => ∑ i ∈ univ.filter (grp · = q.2), (κ i - r i q.1)) (fun e => z e.2 e.1.1)
    (fun e => hz0 _ _)
    (fun A => by
      rw [sum_slice]
      simp only [sumRank]
      push_cast
      exact sum_le_sum fun i _ => hrank i _)
    (by
      rw [sum_slice]
      simp only [sumRank]
      push_cast
      refine sum_congr rfl fun i _ => ?_
      have : slice (univ : Finset (Y × ι)) i = univ := by ext; simp [mem_slice]
      rw [this, hr i, htot i]
      push_cast; rfl)
    (fun p => by
      rw [← mul_le_mul_iff_left₀ hkR]
      refine le_trans ?_ hload
      rw [sum_slice, sum_mul, mul_sum]
      refine sum_le_sum fun i _ => ?_
      induction p using Sym2.ind with
      | _ u v =>
      have hc : (slice (univ.filter fun e : Y × ι => s(e.1.1.1, e.1.1.2) = s(u, v)) i).card ≤ 2 := by
        rw [← card_map (Function.Embedding.subtype _)]
        refine (card_le_card (t := {(u, v), (v, u)}) fun a ha => ?_).trans card_le_two
        obtain ⟨⟨a, ha'⟩, hb, rfl⟩ := mem_map.1 ha
        rw [mem_slice, mem_filter] at hb
        have h := hb.2
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mem_insert.2 (Or.inl (Prod.ext h1 h2))
        · exact mem_insert.2 (Or.inr (mem_singleton.2 (Prod.ext h1 h2)))
      have hnn : 0 ≤ α (grp i) * (κ i / k : ℝ) := mul_nonneg (hα0 _).le (by positivity)
      have h1 : ∑ y ∈ slice (univ.filter fun e : Y × ι => s(e.1.1.1, e.1.1.2) = s(u, v)) i, α (grp i) * z i y.1 ≤
          2 * (α (grp i) * (κ i / k : ℝ)) := by
        refine (sum_le_card_nsmul _ _ (α (grp i) * (κ i / k : ℝ)) fun y _ => mul_le_mul_of_nonneg_left (hzk i y.1) (hα0 _).le).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hnn
      refine (mul_le_mul_of_nonneg_right h1 hkR.le).trans (le_of_eq ?_)
      field_simp)
    (fun q _ => by
      obtain ⟨h, j⟩ := q
      push_cast
      rw [sum_slice, sum_filter]
      refine sum_le_sum fun i _ => ?_
      split_ifs with hij
      · rw [Nat.cast_sub (hrκ i h)]
        refine le_trans (le_of_eq ?_) (hzr i h)
        have : slice (univ.filter fun e : Y × ι => (e.1.1.2, grp e.2) = (h, j)) i = univ.filter fun a : Y => a.1.2 = h := by
          ext; simp [mem_slice, hij]
        rw [this, sum_arcs (z i) (hzG i) (fun a => a.2 = h), sum_filter, Fintype.sum_prod_type]
        simp
      · refine (sum_eq_zero fun y hy => absurd ?_ hij).le
        rw [mem_slice, mem_filter] at hy
        exact (Prod.ext_iff.1 hy.2).2)
  have hmem : ∀ i a, a ∈ (slice B i).map (Function.Embedding.subtype _) ↔ ∃ h : G.Adj a.1 a.2, ((⟨a, h⟩ : Y), i) ∈ B := fun i a => by
    simp [mem_slice]
  have hind : ∀ i, (ρ i).Indep (slice B i) := fun i A => by
    have h := hB2 (A ×ˢ {i})
    simp only [sumRank] at h
    rw [sum_eq_single i] at h
    · have h1 : slice (A ×ˢ {i}) i = A := by ext; simp [mem_slice]
      rw [h1] at h
      refine le_trans ?_ h
      refine Int.ofNat_le.2 (card_le_card_of_injOn (fun a => (a, i)) (fun a ha => ?_) fun a _ b _ h => (Prod.ext_iff.1 h).1)
      have ha := mem_inter.1 (mem_coe.1 ha)
      exact mem_coe.2 (mem_inter.2 ⟨mem_slice.1 ha.1, mem_product.2 ⟨ha.2, mem_singleton_self _⟩⟩)
    · intro j _ hj
      have : slice (A ×ˢ {i}) j = ∅ := by
        refine eq_empty_of_forall_notMem fun a ha => hj ?_
        rw [mem_slice, mem_product] at ha
        exact mem_singleton.1 ha.2
      rw [this, (ρ j).empty]
    · intro h; exact absurd (mem_univ _) h
  have hle : ∀ i, ((slice B i).card : ℤ) ≤ (ρ i).r univ := fun i => by
    have := hind i univ
    rwa [inter_univ] at this
  have hcard : ∀ i, ((slice B i).card : ℤ) = (ρ i).r univ := by
    have h1 : ∑ i, ((slice B i).card : ℤ) = ∑ i, (ρ i).r univ := by
      have h2 : (B.card : ℤ) = ∑ i, ((slice B i).card : ℤ) := by
        rw [card_eq_sum_ones, sum_slice]; push_cast; simp
      rw [← h2, hB1]
      simp only [sumRank]
      refine sum_congr rfl fun i _ => ?_
      congr 1
      ext; simp [mem_slice]
    intro i
    exact (sum_eq_sum_iff_of_le fun i _ => hle i).1 h1 i (mem_univ i)
  refine ⟨fun i => (slice B i).map (Function.Embedding.subtype _), fun i => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a ha
    exact ((hmem i a).1 ha).1
  · intro S W hS hSW
    rw [filter_map, card_map]
    have := hρ1 i _ (hind i) S W hS hSW
    rw [Nat.cast_one, one_mul] at this
    exact this
  · rw [card_map, hcard i, hr i]
  · intro i hi a ha ha'
    obtain ⟨h, hb⟩ := (hmem i a).1 ha
    obtain ⟨h', hb'⟩ := (hmem i a.swap).1 ha'
    have := congrArg Prod.fst (hB3 _ hb _ hb' Sym2.eq_swap)
    simp only [hi, ite_true, Option.some.injEq] at this
    exact h.ne (congrArg Prod.fst (congrArg Subtype.val this))
  · intro j hj h
    have h2 := hB4 (h, j) hj
    simp only at h2
    have h3 : ∑ i ∈ univ.filter (grp · = j), (((slice B i).map (Function.Embedding.subtype _)).filter (·.2 = h)).card ≤
        (B.filter fun e => (e.1.1.2, grp e.2) = (h, j)).card := by
      rw [card_eq_sum_ones (B.filter _), sum_slice]
      refine le_trans (sum_le_sum fun i hi => ?_) (sum_le_sum_of_subset (subset_univ (univ.filter (grp · = j))))
      rw [filter_map, card_map, ← card_eq_sum_ones]
      refine card_le_card fun a ha => ?_
      have ha := mem_filter.1 ha
      refine mem_slice.2 (mem_filter.2 ⟨mem_slice.1 ha.1, ?_⟩)
      have := ha.2
      simp only [Function.comp, Function.Embedding.subtype_apply] at this
      simp [this, (mem_filter.1 hi).2]
    have h4 : ∑ i ∈ univ.filter (grp · = j), (κ i - r i h) + ∑ i ∈ univ.filter (grp · = j), r i h =
        ∑ i ∈ univ.filter (grp · = j), κ i := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hrκ i h)
    rw [sum_add_distrib]
    beta_reduce
    omega
  · intro i j hij a ha
    obtain ⟨h, hb⟩ := (hmem i a).1 ha
    refine ⟨fun ha' => ?_, fun ha' => ?_⟩
    · obtain ⟨h', hb'⟩ := (hmem j a).1 ha'
      exact hij (congrArg Prod.snd (hB3 _ hb _ hb' rfl))
    · obtain ⟨h', hb'⟩ := (hmem j a.swap).1 ha'
      exact hij (congrArg Prod.snd (hB3 _ hb _ hb' Sym2.eq_swap))

/-! ### Undirected classes -/

/-- The underlying graph of a set of arcs. -/
def und (F : Finset (V × V)) : SimpleGraph V := SimpleGraph.fromRel fun u v => (u, v) ∈ F

theorem und_le {G : SimpleGraph V} {κ : ℕ} {F : Finset (V × V)} (hF : IsCountBase G κ F) : und F ≤ G := by
  intro u v huv
  rw [und, SimpleGraph.fromRel_adj] at huv
  rcases huv.2 with h | h
  · exact hF.adj _ h
  · exact (hF.adj _ h).symm

omit [Fintype V] [DecidableEq V] in
theorem und_disjoint {F F' : Finset (V × V)} (h : ∀ e ∈ F, e ∉ F' ∧ e.swap ∉ F') : Disjoint (und F) (und F') := by
  rw [SimpleGraph.disjoint_left]
  intro u v h1 h2
  rw [und, SimpleGraph.fromRel_adj] at h1 h2
  rcases h1.2 with h1 | h1 <;> rcases h2.2 with h2 | h2
  · exact (h _ h1).1 h2
  · exact (h _ h1).2 h2
  · exact (h _ h1).2 h2
  · exact (h _ h1).1 h2

/-- A base with all indegrees at most `κ + a`, where `κ > (2 + a)(c - 1)`, is `c`-connected, even if it contains both orientations
of some edges. -/
theorem count_base_connected {G : SimpleGraph V} {c κ a : ℕ} (hc : 1 ≤ c) (hκ : (2 + a) * (c - 1) < κ) (hn : c < Fintype.card V)
    {F : Finset (V × V)} (hF : IsCountBase G κ F) (hin : ∀ h, (F.filter (·.2 = h)).card ≤ κ + a) : IsKConnected (und F) c := by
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
    rw [und, SimpleGraph.fromRel_adj] at this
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
  have h2 : ∑ h ∈ W, (F.filter (·.2 = h)).card ≤ W.card * (κ + a) := by
    simpa using sum_le_card_nsmul W (fun h => (F.filter (·.2 = h)).card) (κ + a) fun h _ => hin h
  have h3 := hF.count A W hA hAW
  have h4 := hF.count B W hB hBW
  have h5 := hF.card
  unfold bf at h3 h4
  rw [hcardV] at h5
  have h6 : (F.card : ℤ) ≤ (F.filter (Ind A W)).card + (F.filter (Ind B W)).card + W.card * (κ + a) := by
    exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
  push_cast at h5
  have h7 : (κ : ℤ) ≤ (2 + a) * W.card := by nlinarith
  have h8 : (2 + a) * W.card ≤ (2 + a) * (c - 1) := Nat.mul_le_mul_left _ (by omega)
  have h9 : κ ≤ (2 + a) * W.card := by exact_mod_cast h7
  omega

/-- A base of `N_1` contains a spanning tree. -/
theorem count_base_tree {G : SimpleGraph V} (hn : 1 < Fintype.card V) {F : Finset (V × V)} (hF : IsCountBase G 1 F) :
    ∃ T : SimpleGraph V, T ≤ und F ∧ T.IsTree := by
  have h := (count_base_connected (c := 1) (a := F.card) le_rfl (by simp) hn hF
    fun h => (card_le_card (filter_subset _ _)).trans (Nat.le_add_left _ _)).2 ∅ (by simp)
  have hs : {v : V | v ∉ (∅ : Finset V)} = Set.univ := by ext; simp
  rw [hs] at h
  exact ((SimpleGraph.induceUnivIso (und F)).connected_iff.1 h).exists_isTree_le

omit [Fintype V] [DecidableEq V] in
/-- A subgraph that is edge-disjoint from all `T i` survives the deletion of the `T i`. -/
theorem le_deleteEdges {G H : SimpleGraph V} {τ : Type*} {T : τ → SimpleGraph V} (hH : H ≤ G) (hd : ∀ i, Disjoint H (T i)) :
    H ≤ G.deleteEdges (⋃ i, (T i).edgeSet) := by
  intro u v huv
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨hH huv, fun h => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
  exact SimpleGraph.disjoint_left.1 (hd i) u v huv hi

/-- **Asymmetric packing.** Classes `i : ι` with connectivity `c i`, row violation `a i` and weight `α i < a i / (a i + 1)`, and `t` spanning
trees; `κ i = (2 + a i)(c i - 1) + 1`. -/
theorem packing_asymmetric (G : SimpleGraph V) {ι : Type*} [Fintype ι] [Nonempty ι] {t k : ℕ} (c a : ι → ℕ) (hc : ∀ i, 1 ≤ c i)
    (α : ι → ℝ) (hα0 : ∀ i, 0 < α i) (hα : ∀ i, α i * (a i + 1) < a i) (lam : ℝ) (h1 : ∀ i j, i ≠ j → lam ≤ α i + α j - 1)
    (h2 : 1 ≤ t → ∀ i, lam ≤ α i) (hk2 : ∀ i, 2 * ((2 + a i) * (c i - 1) + 1) ≤ k)
    (hk : 2 * (∑ i, α i * (((2 + a i) * (c i - 1) + 1 : ℕ) : ℝ) + t) ≤ lam * k) (hG : IsKConnected G k) :
    ∃ (H : ι → SimpleGraph V) (T : Fin t → SimpleGraph V), (∀ i, H i ≤ G ∧ IsKConnected (H i) (c i)) ∧ (∀ i, T i ≤ G ∧ (T i).IsTree) ∧
      (∀ i j, i ≠ j → Disjoint (H i) (H j)) ∧ (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧ ∀ i j, Disjoint (H i) (T j) := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hk0 : 0 < k := by have := hk2 i0; omega
  have hα1 : ∀ i, α i < 1 := fun i => by
    by_contra h
    have h3 := mul_le_mul_of_nonneg_right (not_lt.1 h) (by positivity : (0 : ℝ) ≤ (a i : ℝ) + 1)
    linarith [hα i]
  -- we may assume `lam < 1`
  obtain ⟨lam, hl, h1, h2, hk⟩ : ∃ lam' : ℝ, lam' < 1 ∧ (∀ i j, i ≠ j → lam' ≤ α i + α j - 1) ∧ (1 ≤ t → ∀ i, lam' ≤ α i) ∧
      2 * (∑ i, α i * (((2 + a i) * (c i - 1) + 1 : ℕ) : ℝ) + t) ≤ lam' * k := by
    by_cases ht : 1 ≤ t
    · exact ⟨lam, (h2 ht i0).trans_lt (hα1 i0), h1, h2, hk⟩
    by_cases hs : ∃ i j : ι, i ≠ j
    · obtain ⟨i, j, hij⟩ := hs
      exact ⟨lam, by linarith [h1 i j hij, hα1 i, hα1 j], h1, h2, hk⟩
    · push Not at hs
      refine ⟨α i0, hα1 i0, fun i j hij => absurd (hs i j) hij, fun h => absurd h ht, ?_⟩
      have : (univ : Finset ι) = {i0} := by ext i; simp [hs i i0]
      have ht0 : t = 0 := by omega
      rw [this, sum_singleton, ht0]
      have := mul_le_mul_of_nonneg_left (by exact_mod_cast hk2 i0 : ((2 * ((2 + a i0) * (c i0 - 1) + 1) : ℕ) : ℝ) ≤ k) (hα0 i0).le
      push_cast at this ⊢
      linarith
  obtain ⟨B, hB, -, hin, hd⟩ := exists_bases_gen (G := G) (k := k) (ι := ι ⊕ Fin t) (J := ι ⊕ Fin t)
    (Sum.elim (fun i => (2 + a i) * (c i - 1) + 1) fun _ => 1) (by rintro (i | i) <;> simp) hk0
    (by rintro (i | i); · exact hk2 i
        · simp only [Sum.elim_inr]; have := hk2 i0; omega) hG (fun _ _ => 0) (fun _ _ => Nat.zero_le _) (fun _ => by simp) id (fun _ => False)
    (Sum.elim α fun _ => 1) (Sum.elim a fun _ => 0) lam (by rintro (i | i) <;> simp [hα0]) (by rintro (i | i) <;> simp [(hα1 _).le])
    (by
      rintro (i | i) h
      · simp only [Sum.elim_inl]; linarith [hα i]
      · simp at h) hl
    (by
      rintro (i | i) (j | j) hij
      · have := h1 i j fun h => hij (by rw [h])
        simp only [id, Sum.elim_inl]; linarith
      · have := h2 (by have := j.2; omega) i
        simp only [id, Sum.elim_inl, Sum.elim_inr]; linarith
      · have := h2 (by have := i.2; omega) j
        simp only [id, Sum.elim_inl, Sum.elim_inr]; linarith
      · simp only [id, Sum.elim_inr]; linarith) (fun _ h => h.elim)
    (by simpa [Fintype.sum_sum_type] using hk)
  have hn := hG.1
  choose T hT hT' using fun i => count_base_tree (by have := hk2 i0; omega) (hB (Sum.inr i))
  refine ⟨fun i => und (B (Sum.inl i)), T, fun i => ⟨und_le (hB _), ?_⟩, fun i => ⟨(hT i).trans (und_le (hB _)), hT' i⟩, ?_, ?_, ?_⟩
  · refine count_base_connected (a := a i) (hc i) (Nat.lt_succ_self _) ?_ (hB (Sum.inl i)) fun h => ?_
    · have h3 := hk2 i
      have h4 : 2 * (c i - 1) ≤ (2 + a i) * (c i - 1) := Nat.mul_le_mul_right _ (by omega)
      have := hc i
      omega
    · have := hin (Sum.inl i) (hα1 i) h
      have hf : (univ.filter fun x : ι ⊕ Fin t => id x = Sum.inl i) = {Sum.inl i} := by ext; simp
      rw [hf, sum_singleton, sum_singleton] at this
      simpa using this
  · exact fun i j hij => und_disjoint (hd _ _ fun h => hij (Sum.inl.inj h))
  · exact fun i j hij => (und_disjoint (hd _ _ fun h => hij (Sum.inr.inj h))).mono (hT i) (hT j)
  · exact fun i j => (und_disjoint (hd _ _ (by simp))).mono_right (hT j)

/-- **Edge-disjoint spanning trees with highly connected complement.** For `c ≥ 1` and `k ≥ 6c - 3 + 4t` every `k`-connected graph has
`t` edge-disjoint spanning trees such that the graph without their edges is `c`-connected. -/
theorem trees_linear (G : SimpleGraph V) {c t k : ℕ} (hc : 1 ≤ c) (hk : 6 * c - 3 + 4 * t ≤ k) (hG : IsKConnected G k) :
    ∃ T : Fin t → SimpleGraph V, (∀ i, T i ≤ G ∧ (T i).IsTree) ∧ (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
      IsKConnected (G.deleteEdges (⋃ i, (T i).edgeSet)) c := by
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hα : 0 < ((4 * t + 1) / (2 * (4 * t + 2)) : ℝ) := by positivity
  have hα2 : ((4 * t + 1) / (2 * (4 * t + 2)) : ℝ) * 2 < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
  have hα3 : (2 * t : ℝ) ≤ ((4 * t + 1) / (2 * (4 * t + 2)) : ℝ) * (4 * t + 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
  obtain ⟨H, T, hH, hT, -, hTT, hHT⟩ := packing_asymmetric G (ι := Unit) (t := t) (k := k) (fun _ => c) (fun _ => 1) (fun _ => hc)
    (fun _ => (4 * t + 1) / (2 * (4 * t + 2))) (fun _ => hα) (fun _ => by push_cast; linarith) _
    (fun i j h => absurd (Subsingleton.elim i j) h) (fun _ _ => le_rfl) (fun _ => by omega)
    (by
      have h1 : ((2 * ((2 + 1) * (c - 1) + 1) + (4 * t + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega)
      have h2 := mul_le_mul_of_nonneg_left h1 hα.le
      rw [Fintype.sum_unique]
      push_cast at h2 ⊢
      linarith) hG
  exact ⟨T, hT, hTT, isKConnected_mono (le_deleteEdges (hH ()).1 (hHT ())) (hH ()).2⟩

/-- **A spanning tree with highly connected complement**, `k ≥ 6c + 1`. -/
theorem tree_linear_sharp (G : SimpleGraph V) {c k : ℕ} (hc : 1 ≤ c) (hk : 6 * c + 1 ≤ k) (hG : IsKConnected G k) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ IsKConnected (G.deleteEdges T.edgeSet) c := by
  obtain ⟨T, hT, -, h⟩ := trees_linear G (t := 1) hc (by omega) hG
  refine ⟨T 0, (hT 0).1, (hT 0).2, ?_⟩
  have : (⋃ i, (T i).edgeSet) = (T 0).edgeSet := by ext; simp
  rwa [this] at h

/-! ### Orientations -/

/-- **Reorientation lemma** (Hall's theorem) without a bound on the indegrees: the number of reversed arcs at `h` is at most
`indegree h + r h + 1 - κ`. -/
theorem reorient_gen {G : SimpleGraph V} {κ : ℕ} (hκ : 2 ≤ κ) {F : Finset (V × V)} (hF : IsBase G κ F) (r : V → ℕ) (hr1 : ∀ v, r v ≤ 1)
    (hr : ∑ v, r v = κ) :
    ∃ F' : Finset (V × V), (∀ a ∈ F', a ∈ F ∨ a.swap ∈ F) ∧ (∀ a ∈ F', a.swap ∉ F') ∧
      ∀ S T W : Finset V, T.Nonempty → Disjoint S T → Disjoint S W → Disjoint T W → S ∪ T ∪ W = univ →
        (∀ s ∈ S, ∀ t ∈ T, (s, t) ∉ F') → κ + W.card * κ ≤ ∑ v ∈ T, r v + ∑ h ∈ W, ((F.filter (·.2 = h)).card + r h + 2) := by
  classical
  have hV : (0 : ℕ) < Fintype.card V := by
    by_contra h0
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    simp at hr; omega
  have hpos : ∀ v, 0 < κ - r v := fun v => by have := hr1 v; omega
  -- the admissible slots of an arc
  let sl : F → Finset (Σ v : V, Fin (κ - r v)) := fun a =>
    univ.filter fun s => s.1 = a.1.2 ∨ (s.1 = a.1.1 ∧ s.2.val = 0)
  have hall : ∀ A : Finset F, A.card ≤ (A.biUnion sl).card := by
    intro A
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    set H := A.image (fun a => a.1.2) with hH
    set Q := (A.image (fun a => a.1.1)) \ H with hQ
    have h1 : A.card ≤ (F.filter (Ind H Q)).card := by
      refine Finset.card_le_card_of_injOn (fun a => a.1) ?_ (fun a _ b _ h => Subtype.ext h)
      intro a ha
      have ha' : a ∈ A := ha
      simp only [coe_filter, Set.mem_ofPred_eq, Ind]
      refine ⟨a.2, mem_image_of_mem _ ha', ?_⟩
      by_cases h : a.1.1 ∈ H
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem (fun a : F => a.1.1) ha', h⟩)
    have h2 := hF.count H Q (hA.image _) disjoint_sdiff
    have h3 : (H.sigma fun v => (univ : Finset (Fin (κ - r v)))) ∪
        (Q.sigma fun v => ({⟨0, hpos v⟩} : Finset (Fin (κ - r v)))) ⊆ A.biUnion sl := by
      intro s hs
      rw [mem_union, mem_sigma, mem_sigma] at hs
      rw [mem_biUnion]
      rcases hs with ⟨hs, -⟩ | ⟨hs, h0⟩
      · obtain ⟨a, ha, hh⟩ := mem_image.mp hs
        exact ⟨a, ha, mem_filter.mpr ⟨mem_univ _, Or.inl hh.symm⟩⟩
      · obtain ⟨a, ha, hh⟩ := mem_image.mp (mem_sdiff.mp hs).1
        refine ⟨a, ha, mem_filter.mpr ⟨mem_univ _, Or.inr ⟨hh.symm, ?_⟩⟩⟩
        rw [mem_singleton] at h0
        rw [h0]
    have h4 := card_le_card h3
    rw [card_union_of_disjoint, card_sigma, card_sigma] at h4
    · simp only [card_univ, Fintype.card_fin, card_singleton, sum_const, smul_eq_mul, mul_one] at h4
      have h5 : ∑ v ∈ H, (κ - r v) + ∑ v ∈ H, r v = H.card * κ := by
        rw [← sum_add_distrib, sum_congr rfl (fun v _ => Nat.sub_add_cancel (by have := hr1 v; omega : r v ≤ κ))]
        simp
      have h6 : ∑ v ∈ H, r v ≤ κ := hr ▸ sum_le_sum_of_subset (subset_univ H)
      unfold bf at h2
      zify at h1 h4 h5 h6 ⊢
      nlinarith
    · rw [Finset.disjoint_left]
      intro s hs hs'
      exact (mem_sdiff.mp (mem_sigma.mp hs').1).2 (mem_sigma.mp hs).1
  obtain ⟨f, hfi, hfs⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective sl).mp hall
  have hfs' : ∀ a : F, (f a).1 = a.1.2 ∨ ((f a).1 = a.1.1 ∧ (f a).2.val = 0) := fun a => (mem_filter.mp (hfs a)).2
  have hcard : Fintype.card F = Fintype.card (Σ v : V, Fin (κ - r v)) := by
    rw [Fintype.card_coe, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have h5 : ∑ v, (κ - r v) + ∑ v, r v = Fintype.card V * κ := by
      rw [← sum_add_distrib, sum_congr rfl (fun v _ => Nat.sub_add_cancel (by have := hr1 v; omega : r v ≤ κ))]
      simp
    have := hF.card
    rw [hr] at h5
    zify at h5 ⊢
    linarith
  have hfb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi, hcard⟩
  have hne : ∀ a : F, a.1.1 ≠ a.1.2 := fun a => (hF.adj _ a.2).ne
  -- number of arcs with slot in a given set
  have hslot : ∀ T : Finset V, (univ.filter fun a : F => (f a).1 ∈ T).card = ∑ v ∈ T, (κ - r v) := by
    intro T
    have : ((univ.filter fun a : F => (f a).1 ∈ T).image f) = T.sigma fun v => (univ : Finset (Fin (κ - r v))) := by
      ext s
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_sigma, and_true]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hs
        obtain ⟨a, rfl⟩ := hfb.2 s
        exact ⟨a, hs, rfl⟩
    rw [← card_image_of_injective _ hfi, this, card_sigma]
    simp
  -- the number of arcs entering `h` that are reversed
  have hrev : ∀ h : V, (univ.filter fun a : F => a.1.2 = h ∧ (f a).1 ≠ h).card + κ ≤ (F.filter (·.2 = h)).card + r h + 1 := by
    intro h
    have e1 : (univ.filter fun a : F => a.1.2 = h).card = (F.filter (·.2 = h)).card := by
      rw [← card_image_of_injective _ Subtype.val_injective]
      congr 1
      ext a
      simp only [mem_image, mem_filter, mem_univ, true_and, Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right]
      tauto
    have e2 : (univ.filter fun a : F => (f a).1 = h).card = κ - r h := by
      have := hslot {h}
      simpa using this
    have e3 : (univ.filter fun a : F => (f a).1 = h ∧ a.1.2 ≠ h).card ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      simp only [mem_filter, mem_univ, true_and] at ha hb
      apply hfi
      have ha0 : (f a).2.val = 0 := by
        rcases hfs' a with h' | h'
        · exact absurd (h'.symm.trans ha.1) ha.2
        · exact h'.2
      have hb0 : (f b).2.val = 0 := by
        rcases hfs' b with h' | h'
        · exact absurd (h'.symm.trans hb.1) hb.2
        · exact h'.2
      have key : ∀ s t : (Σ v : V, Fin (κ - r v)), s.1 = t.1 → s.2.val = 0 → t.2.val = 0 → s = t := by
        rintro ⟨u, x⟩ ⟨w, y⟩ huw hx hy
        obtain rfl : u = w := huw
        have : x = y := Fin.ext (hx.trans hy.symm)
        rw [this]
      exact key _ _ (ha.1.trans hb.1.symm) ha0 hb0
    have e4 : (univ.filter fun a : F => a.1.2 = h ∧ (f a).1 ≠ h).card + (univ.filter fun a : F => (f a).1 = h).card
        ≤ (univ.filter fun a : F => a.1.2 = h).card + (univ.filter fun a : F => (f a).1 = h ∧ a.1.2 ≠ h).card := by
      rw [← card_union_of_disjoint, ← card_union_of_disjoint]
      · apply card_le_card
        intro a
        simp only [mem_union, mem_filter, mem_univ, true_and]
        tauto
      · rw [Finset.disjoint_left]; intro a; simp only [mem_filter, mem_univ, true_and]; tauto
      · rw [Finset.disjoint_left]; intro a; simp only [mem_filter, mem_univ, true_and]; tauto
    have := hpos h
    omega
  -- the new orientation
  let g : F → V × V := fun a => if (f a).1 = a.1.2 then a.1 else a.1.swap
  have hg1 : ∀ a : F, (f a).1 = a.1.2 → g a = a.1 := fun a h => ite_eq_left h
  have hg2 : ∀ a : F, (f a).1 ≠ a.1.2 → g a = a.1.swap := fun a h => ite_eq_right h
  have hg : ∀ a : F, g a = a.1 ∨ g a = a.1.swap := fun a => by
    by_cases h : (f a).1 = a.1.2
    · exact Or.inl (hg1 a h)
    · exact Or.inr (hg2 a h)
  refine ⟨univ.image g, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, -, rfl⟩ := mem_image.mp hx
    rcases hg a with h | h <;> rw [h]
    · exact Or.inl a.2
    · right; rw [Prod.swap_swap]; exact a.2
  · intro x hx hx'
    obtain ⟨a, -, rfl⟩ := mem_image.mp hx
    obtain ⟨b, -, hb⟩ := mem_image.mp hx'
    have hab : a = b := by
      apply Subtype.ext
      rcases hg a with h | h <;> rcases hg b with h' | h' <;> rw [h, h'] at hb
      · exact absurd (hb ▸ b.2) (hF.anti _ a.2)
      · exact (Prod.swap_injective hb).symm
      · rw [Prod.swap_swap] at hb; exact hb.symm
      · rw [Prod.swap_swap] at hb; exact absurd (hb ▸ a.2) (hF.anti _ b.2)
    subst hab
    have h2 : (g a).1 = (g a).2 := congrArg Prod.fst hb
    rcases hg a with h | h <;> rw [h] at h2
    · exact hne a h2
    · exact hne a h2.symm
  · intro S T W hT hST hSW hTW huniv hno
    have hcov : ∀ v, v ∉ S → v ∈ T ∪ W := by
      intro v hv
      have := mem_univ v
      rw [← huniv, mem_union, mem_union] at this
      rw [mem_union]; tauto
    have c1 : (univ.filter fun a : F => (f a).1 ∈ T) ⊆ (univ.filter fun a : F => Ind T W a.1) ∪
        W.biUnion fun h => univ.filter fun a : F => a.1.2 = h ∧ (f a).1 ≠ h := by
      intro a ha
      have ha' : (f a).1 ∈ T := (mem_filter.mp ha).2
      have hmem : g a ∈ univ.image g := mem_image_of_mem g (mem_univ a)
      by_cases h : (f a).1 = a.1.2
      · rw [hg1 a h] at hmem
        refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h ▸ ha', hcov _ fun hs => ?_⟩)
        exact hno _ hs _ (h ▸ ha') hmem
      · rw [hg2 a h] at hmem
        have h' : (f a).1 = a.1.1 := by
          rcases hfs' a with h' | h'
          · exact absurd h' h
          · exact h'.1
        have h2 := hcov a.1.2 fun hs => hno _ hs _ (h' ▸ ha') hmem
        rcases mem_union.mp h2 with h2 | h2
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h2, mem_union_left _ (h' ▸ ha')⟩)
        · exact mem_union_right _ (mem_biUnion.mpr ⟨_, h2, mem_filter.mpr ⟨mem_univ _, rfl, h⟩⟩)
    have c2 := (card_le_card c1).trans (card_union_le _ _)
    have c3 : (W.biUnion fun h => univ.filter fun a : F => a.1.2 = h ∧ (f a).1 ≠ h).card + W.card * κ ≤
        ∑ h ∈ W, ((F.filter (·.2 = h)).card + r h + 1) := by
      refine (Nat.add_le_add_right card_biUnion_le _).trans ?_
      rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib]
      exact sum_le_sum fun h _ => hrev h
    have c4 : (univ.filter fun a : F => Ind T W a.1).card ≤ (F.filter (Ind T W)).card :=
      Finset.card_le_card_of_injOn (fun a => a.1) (fun a ha => mem_filter.mpr ⟨a.2, (mem_filter.mp ha).2⟩)
        (fun a _ b _ h => Subtype.ext h)
    have c5 := hF.count T W hT hTW
    rw [hslot] at c2
    have h5 : ∑ v ∈ T, (κ - r v) + ∑ v ∈ T, r v = T.card * κ := by
      rw [← sum_add_distrib, sum_congr rfl (fun v _ => Nat.sub_add_cancel (by have := hr1 v; omega : r v ≤ κ))]
      simp
    have h6 : ∑ h ∈ W, ((F.filter (·.2 = h)).card + r h + 2) = ∑ h ∈ W, ((F.filter (·.2 = h)).card + r h + 1) + W.card := by
      rw [card_eq_sum_ones, ← sum_add_distrib]
    rw [h6]
    unfold bf at c5
    zify at c2 c3 c4 h5 ⊢
    linarith

/-- Two reoriented bases, the second one reversed, form a strongly connected digraph; joint bound on the indegrees of the two bases. -/
theorem strong_of_two_joint {c κ : ℕ} (hκ : 7 * (c - 1) < κ) (hn : c < Fintype.card V) (r : V → ℕ) (hr : ∑ v, r v ≤ κ)
    {F₁ F₂ : Finset (V × V)} (m₁ m₂ : V → ℕ) (hm : ∀ h, (m₁ h + r h) + (m₂ h + r h) ≤ 2 * κ + 3)
    (h₁ : ∀ S T W : Finset V, T.Nonempty → Disjoint S T → Disjoint S W → Disjoint T W → S ∪ T ∪ W = univ →
        (∀ s ∈ S, ∀ t ∈ T, (s, t) ∉ F₁) → κ + W.card * κ ≤ ∑ v ∈ T, r v + ∑ h ∈ W, (m₁ h + r h + 2))
    (h₂ : ∀ S T W : Finset V, T.Nonempty → Disjoint S T → Disjoint S W → Disjoint T W → S ∪ T ∪ W = univ →
        (∀ s ∈ S, ∀ t ∈ T, (s, t) ∉ F₂) → κ + W.card * κ ≤ ∑ v ∈ T, r v + ∑ h ∈ W, (m₂ h + r h + 2)) :
    IsStronglyKConnected (fun u v => (u, v) ∈ F₁ ∨ (v, u) ∈ F₂) c := by
  classical
  refine ⟨hn, fun W hW u v hu hv => ?_⟩
  by_contra hnot
  set R : V → V → Prop := fun a b => ((a, b) ∈ F₁ ∨ (b, a) ∈ F₂) ∧ a ∉ W ∧ b ∉ W with hR
  set S : Finset V := univ.filter fun x => x ∉ W ∧ Relation.ReflTransGen R u x with hS
  set T : Finset V := univ.filter fun x => x ∉ W ∧ ¬ Relation.ReflTransGen R u x with hT
  have huS : u ∈ S := mem_filter.mpr ⟨mem_univ _, hu, Relation.ReflTransGen.refl⟩
  have hvT : v ∈ T := mem_filter.mpr ⟨mem_univ _, hv, hnot⟩
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]; intro x; simp only [hS, hT, mem_filter]; tauto
  have hSW : Disjoint S W := by
    rw [Finset.disjoint_left]; intro x; simp only [hS, mem_filter]; tauto
  have hTW : Disjoint T W := by
    rw [Finset.disjoint_left]; intro x; simp only [hT, mem_filter]; tauto
  have hun : S ∪ T ∪ W = univ := by
    ext x; simp only [hS, hT, mem_union, mem_filter, mem_univ, true_and, iff_true]; tauto
  have hno : ∀ s ∈ S, ∀ t ∈ T, ¬ ((s, t) ∈ F₁ ∨ (t, s) ∈ F₂) := by
    intro s hs t ht hst
    obtain ⟨-, hs1, hs2⟩ := mem_filter.mp hs
    obtain ⟨-, ht1, ht2⟩ := mem_filter.mp ht
    exact ht2 (hs2.tail ⟨hst, hs1, ht1⟩)
  have a₁ := h₁ S T W ⟨v, hvT⟩ hST hSW hTW hun fun s hs t ht h => hno s hs t ht (Or.inl h)
  have a₂ := h₂ T S W ⟨u, huS⟩ hST.symm hTW hSW (by rw [union_comm T S]; exact hun) fun t ht s hs h => hno s hs t ht (Or.inr h)
  have a₃ : ∑ x ∈ S, r x + ∑ x ∈ T, r x ≤ κ := by
    rw [← sum_union hST]
    exact (sum_le_sum_of_subset (subset_univ _)).trans hr
  have a₄ : ∑ h ∈ W, (m₁ h + r h + 2) + ∑ h ∈ W, (m₂ h + r h + 2) ≤ W.card * (2 * κ + 7) := by
    rw [← sum_add_distrib]
    exact sum_le_card_nsmul _ _ _ fun h _ => by have := hm h; omega
  have a₅ : W.card * (2 * κ + 7) = 2 * (W.card * κ) + 7 * W.card := by ring
  omega

omit [DecidableEq V] in
/-- Compatible partial orientations extend to an orientation. -/
theorem exists_orientation {G : SimpleGraph V} {τ : Type*} (E : τ → V → V → Prop) (hEadj : ∀ i u v, E i u v → G.Adj u v)
    (hE2 : ∀ i j u v, E i u v → ¬ E j v u) : ∃ D : V → V → Prop, IsOrientation G D ∧ ∀ i u v, E i u v → D u v := by
  classical
  let e := Fintype.equivFin V
  refine ⟨fun u v => (∃ i, E i u v) ∨ (G.Adj u v ∧ (¬ ∃ i, E i v u) ∧ e u < e v), ⟨?_, ?_⟩, fun i u v h => Or.inl ⟨i, h⟩⟩
  · rintro u v (⟨i, h⟩ | h)
    · exact hEadj i u v h
    · exact h.1
  · intro u v huv
    have hne : e u ≠ e v := fun h => huv.ne (e.injective h)
    have hvu := huv.symm
    by_cases h1 : ∃ i, E i u v
    · obtain ⟨i, hi⟩ := h1
      left
      refine ⟨Or.inl ⟨i, hi⟩, ?_⟩
      rintro (⟨j, hj⟩ | h)
      · exact hE2 i j u v hi hj
      · exact h.2.1 ⟨i, hi⟩
    by_cases h2 : ∃ i, E i v u
    · obtain ⟨i, hi⟩ := h2
      right
      refine ⟨Or.inl ⟨i, hi⟩, ?_⟩
      rintro (⟨j, hj⟩ | h)
      · exact hE2 i j v u hi hj
      · exact h.2.1 ⟨i, hi⟩
    rcases lt_or_gt_of_ne hne with h | h
    · left
      refine ⟨Or.inr ⟨huv, h2, h⟩, ?_⟩
      rintro (h' | h')
      · exact h2 h'
      · exact lt_asymm h h'.2.2
    · right
      refine ⟨Or.inr ⟨hvu, h1, h⟩, ?_⟩
      rintro (h' | h')
      · exact h1 h'
      · exact lt_asymm h h'.2.2

/-- **Spanning trees and highly connected orientations.** A `k`-connected graph with `k > ∑ (42 cᵢ - 36) + 4t`, all `cᵢ ≥ 2`, has `t`
edge-disjoint spanning trees such that the graph without their edges has an orientation that contains pairwise arc-disjoint spanning
subdigraphs `Eᵢ`, where `Eᵢ` is strongly `cᵢ`-connected. -/
theorem trees_orientation_multi (G : SimpleGraph V) {l t k : ℕ} (c : Fin l → ℕ) (hc : ∀ i, 2 ≤ c i)
    (hk : ∑ i, (42 * c i - 36) + 4 * t < k) (hG : IsKConnected G k) :
    ∃ (T : Fin t → SimpleGraph V) (D : V → V → Prop) (E : Fin l → V → V → Prop), (∀ i, T i ≤ G ∧ (T i).IsTree) ∧
      (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧ IsOrientation (G.deleteEdges (⋃ i, (T i).edgeSet)) D ∧
      (∀ i, (∀ u v, E i u v → D u v) ∧ IsStronglyKConnected (E i) (c i)) ∧ ∀ i j, i ≠ j → ∀ u v, E i u v → ¬ E j u v := by
  classical
  have hn : k < Fintype.card V := hG.1
  have hk0 : 0 < k := by omega
  have hci : ∀ i, 42 * c i - 36 < k := fun i => by
    have := single_le_sum (f := fun i => 42 * c i - 36) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  have hR : ∀ i, ∃ R : Finset V, R.card = 7 * c i - 6 := fun i => by
    obtain ⟨R, -, hR⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := 7 * c i - 6)
      (by have := hci i; have := hc i; rw [card_univ]; omega)
    exact ⟨R, hR⟩
  choose R hR using hR
  let r : Fin l → V → ℕ := fun i v => if v ∈ R i then 1 else 0
  have hr1 : ∀ i v, r i v ≤ 1 := fun i v => by simp only [r]; split_ifs <;> omega
  have hr : ∀ i, ∑ v, r i v = 7 * c i - 6 := fun i => by simp [r, hR]
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  obtain ⟨δ, hδ, hδ1, hδk⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ δ * k = 1 / 4 :=
    ⟨1 / (4 * k), by positivity, by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith, by field_simp⟩
  have hsum : 6 * (∑ i, ((7 * c i - 6 : ℕ) : ℝ)) + 4 * t + 1 ≤ k := by
    have : 6 * ∑ i, (7 * c i - 6) + 4 * t + 1 ≤ k := by
      have : 6 * ∑ i, (7 * c i - 6) = ∑ i, (42 * c i - 36) := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by omega
      omega
    exact_mod_cast this
  have hS0 : (0 : ℝ) ≤ ∑ i, ((7 * c i - 6 : ℕ) : ℝ) := by positivity
  obtain ⟨B, hB, hBex, hin, hBd⟩ := exists_bases_gen (G := G) (k := k) (ι := (Fin l × Bool) ⊕ Fin t) (J := Fin l ⊕ Unit)
    (Sum.elim (fun p => 7 * c p.1 - 6) fun _ => 1)
    (by rintro (p | i)
        · have := hc p.1; simp only [Sum.elim_inl]; omega
        · simp) hk0
    (by rintro (p | i)
        · have := hc p.1; have := hci p.1; simp only [Sum.elim_inl]; omega
        · have := i.2; simp only [Sum.elim_inr]; omega) hG
    (Sum.elim (fun p => r p.1) fun _ _ => 0)
    (by rintro (p | i) v
        · exact hr1 _ _
        · simp)
    (by rintro (p | i)
        · exact (hr _).le
        · simp)
    (Sum.map Prod.fst fun _ => ()) (fun x => x.isLeft = true) (Sum.elim (fun _ => 3 / 4 - δ) fun _ => 1) (fun _ => 3) (1 / 2 - 2 * δ)
    (by rintro (p | i)
        · simp only [Sum.elim_inl]; linarith
        · simp)
    (by rintro (p | i)
        · simp only [Sum.elim_inl]; linarith
        · simp)
    (by rintro (p | i) h
        · simp only [Sum.elim_inl]; push_cast; linarith
        · simp at h) (by linarith)
    (by rintro (p | i) (q | j) - <;> simp only [Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr] <;> linarith)
    (by rintro (p | i) h
        · simp only [Sum.map_inl, Sum.elim_inl]; linarith
        · simp at h)
    (by
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr,
        Fintype.card_bool, Nat.cast_ofNat, Nat.cast_one, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
      have h3 : 0 ≤ δ * ∑ i, ((7 * c i - 6 : ℕ) : ℝ) := mul_nonneg hδ.le hS0
      nlinarith)
  have hB' : ∀ p : Fin l × Bool, IsBase G (7 * c p.1 - 6) (B (Sum.inl p)) := fun p =>
    ⟨(hB (Sum.inl p)).adj, hBex (Sum.inl p) rfl, (hB (Sum.inl p)).count, (hB (Sum.inl p)).card⟩
  have hjoint : ∀ i h, (((B (Sum.inl (i, false))).filter (·.2 = h)).card + r i h) + (((B (Sum.inl (i, true))).filter (·.2 = h)).card + r i h) ≤
      2 * (7 * c i - 6) + 3 := by
    intro i h
    have h3 := hin (Sum.inl i) (by simp only [Sum.elim_inl]; linarith) h
    have hf : (univ.filter fun x : (Fin l × Bool) ⊕ Fin t => Sum.map Prod.fst (fun _ => ()) x = Sum.inl i) =
        {Sum.inl (i, false), Sum.inl (i, true)} := by
      ext x
      rcases x with ⟨j, b⟩ | x
      · cases b <;> simp
      · simp
    rw [hf, sum_pair (by simp), sum_pair (by simp)] at h3
    simp only [Sum.elim_inl] at h3
    omega
  choose T hT hT' using fun i => count_base_tree (by omega) (hB (Sum.inr i))
  have hre := fun p : Fin l × Bool => reorient_gen (by have := hc p.1; omega : 2 ≤ 7 * c p.1 - 6) (hB' p) (r p.1) (hr1 p.1) (hr p.1)
  choose B' hB1 hB2 hB3 using hre
  -- an edge is used at most once
  have huse : ∀ p q u v, (u, v) ∈ B' p → ((u, v) ∈ B' q ∨ (v, u) ∈ B' q) → p = q := by
    intro p q u v hp hq
    by_contra hpq
    have hq' : (u, v) ∈ B (Sum.inl q) ∨ (v, u) ∈ B (Sum.inl q) := by
      rcases hq with h | h <;> have := hB1 q _ h <;> simp only [Prod.swap_prod_mk] at this <;> tauto
    rcases hB1 p _ hp with h | h
    · have := hBd (Sum.inl p) (Sum.inl q) (fun hh => hpq (Sum.inl.inj hh)) _ h
      simp only [Prod.swap_prod_mk] at this; tauto
    · have := hBd (Sum.inl p) (Sum.inl q) (fun hh => hpq (Sum.inl.inj hh)) _ h
      simp only [Prod.swap_prod_mk] at this; tauto
  have hTE : ∀ p i, Disjoint (und (B (Sum.inl p))) (T i) := fun p i => (und_disjoint (hBd _ _ (by simp))).mono_right (hT i)
  have hadj : ∀ p u v, (u, v) ∈ B' p → (G.deleteEdges (⋃ i, (T i).edgeSet)).Adj u v := by
    intro p u v h
    refine le_deleteEdges (und_le (hB (Sum.inl p))) (hTE p) ?_
    rw [und, SimpleGraph.fromRel_adj]
    rcases hB1 p _ h with h | h
    · exact ⟨((hB (Sum.inl p)).adj _ h).ne, Or.inl h⟩
    · exact ⟨((hB (Sum.inl p)).adj _ h).ne', Or.inr h⟩
  let E : Fin l → V → V → Prop := fun i u v => (u, v) ∈ B' (i, false) ∨ (v, u) ∈ B' (i, true)
  have hEadj : ∀ i u v, E i u v → (G.deleteEdges (⋃ i, (T i).edgeSet)).Adj u v := by
    rintro i u v (h | h)
    · exact hadj _ _ _ h
    · exact (hadj _ _ _ h).symm
  have hE1 : ∀ i j u v, E i u v → E j u v → i = j := by
    rintro i j u v (h | h) (h' | h')
    · exact congrArg Prod.fst (huse _ _ _ _ h (Or.inl h'))
    · exact congrArg Prod.fst (huse _ _ _ _ h (Or.inr h'))
    · exact congrArg Prod.fst (huse _ _ _ _ h (Or.inr h'))
    · exact congrArg Prod.fst (huse _ _ _ _ h (Or.inl h'))
  have hE2 : ∀ i j u v, E i u v → ¬ E j v u := by
    rintro i j u v (h | h) (h' | h')
    · obtain rfl : i = j := congrArg Prod.fst (huse _ _ _ _ h (Or.inr h'))
      exact hB2 _ _ h h'
    · have := congrArg Prod.snd (huse _ _ _ _ h (Or.inl h')); simp at this
    · have := congrArg Prod.snd (huse _ _ _ _ h (Or.inl h')); simp at this
    · obtain rfl : i = j := congrArg Prod.fst (huse _ _ _ _ h (Or.inr h'))
      exact hB2 _ _ h h'
  obtain ⟨D, hD, hED⟩ := exists_orientation E hEadj hE2
  refine ⟨T, D, E, fun i => ⟨(hT i).trans (und_le (hB _)), hT' i⟩,
    fun i j hij => (und_disjoint (hBd _ _ fun h => hij (Sum.inr.inj h))).mono (hT i) (hT j), hD, fun i => ⟨hED i, ?_⟩,
    fun i j hij u v h h' => hij (hE1 i j u v h h')⟩
  have := hc i
  have := hci i
  exact strong_of_two_joint (κ := 7 * c i - 6) (by omega) (by omega) (r i) (hr i).le _ _ (hjoint i) (hB3 (i, false)) (hB3 (i, true))

/-- `t` edge-disjoint spanning trees such that the remaining graph has a strongly `c`-connected orientation. -/
theorem trees_orientation (G : SimpleGraph V) {c t k : ℕ} (hc : 2 ≤ c) (hk : 42 * c - 36 + 4 * t < k) (hG : IsKConnected G k) :
    ∃ T : Fin t → SimpleGraph V, (∀ i, T i ≤ G ∧ (T i).IsTree) ∧ (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
      ∃ D : V → V → Prop, IsOrientation (G.deleteEdges (⋃ i, (T i).edgeSet)) D ∧ IsStronglyKConnected D c := by
  obtain ⟨T, D, E, hT, hd, hD, hE, -⟩ := trees_orientation_multi G (l := 1) (t := t) (fun _ => c) (fun _ => hc) (by simpa using hk) hG
  exact ⟨T, hT, hd, D, hD, (hE 0).2.mono (hE 0).1⟩

/-- **Packing version, different connectivities**, `k > ∑ (42 cᵢ - 36)`. -/
theorem orientation_packing_sharp_multi (G : SimpleGraph V) {l k : ℕ} (c : Fin l → ℕ) (hc : ∀ i, 2 ≤ c i)
    (hk : ∑ i, (42 * c i - 36) < k) (hG : IsKConnected G k) :
    ∃ (D : V → V → Prop) (E : Fin l → V → V → Prop), IsOrientation G D ∧
      (∀ i, (∀ u v, E i u v → D u v) ∧ IsStronglyKConnected (E i) (c i)) ∧ ∀ i j, i ≠ j → ∀ u v, E i u v → ¬ E j u v := by
  obtain ⟨T, D, E, -, -, hD, hE, hd⟩ := trees_orientation_multi G (t := 0) c hc (by simpa using hk) hG
  exact ⟨D, E, by simpa using hD, hE, hd⟩

/-- **Packing version**, `k > (42c - 36) l`. -/
theorem orientation_packing_sharp (G : SimpleGraph V) {c l k : ℕ} (hc : 2 ≤ c) (hk : (42 * c - 36) * l < k) (hG : IsKConnected G k) :
    ∃ (D : V → V → Prop) (E : Fin l → V → V → Prop), IsOrientation G D ∧
      (∀ i, (∀ u v, E i u v → D u v) ∧ IsStronglyKConnected (E i) c) ∧ ∀ i j, i ≠ j → ∀ u v, E i u v → ¬ E j u v := by
  refine orientation_packing_sharp_multi G (fun _ => c) (fun _ => hc) ?_ hG
  simpa [mul_comm] using hk

/-- **Highly connected orientations.** Every `k`-connected graph with `k ≥ 42c - 35` has a strongly `c`-connected orientation. -/
theorem orientation_sharp (G : SimpleGraph V) {c k : ℕ} (hc : 2 ≤ c) (hk : 42 * c ≤ k + 35) (hG : IsKConnected G k) :
    ∃ D : V → V → Prop, IsOrientation G D ∧ IsStronglyKConnected D c := by
  obtain ⟨D, E, hD, hE, -⟩ := orientation_packing_sharp G (l := 1) hc (by omega) hG
  exact ⟨D, hD, (hE 0).2.mono (hE 0).1⟩

end Lin
