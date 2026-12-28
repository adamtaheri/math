import Lin.Pack

/-! # Highly connected orientations: a linear bound in Thomassen's conjecture -/

open Finset Packing

namespace Lin

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `D` is an orientation of `G`: every edge of `G` gets exactly one of its two directions, and `D` has no other arcs. -/
def IsOrientation (G : SimpleGraph V) (D : V → V → Prop) : Prop :=
  (∀ u v, D u v → G.Adj u v) ∧ ∀ u v, G.Adj u v → (D u v ∧ ¬ D v u) ∨ (D v u ∧ ¬ D u v)

/-- `D` is strongly `c`-connected: more than `c` vertices, and after deleting fewer than `c` vertices every remaining vertex
can be reached from every other one by a directed walk. -/
def IsStronglyKConnected (D : V → V → Prop) (c : ℕ) : Prop :=
  c < Fintype.card V ∧ ∀ W : Finset V, W.card < c → ∀ u v, u ∉ W → v ∉ W →
    Relation.ReflTransGen (fun a b => D a b ∧ a ∉ W ∧ b ∉ W) u v

/-- **Reorientation lemma** (Hall's theorem). -/
theorem reorient {G : SimpleGraph V} {κ : ℕ} (hκ : 2 ≤ κ) {F : Finset (V × V)} (hF : IsBase G κ F) (r : V → ℕ) (hr1 : ∀ v, r v ≤ 1)
    (hr : ∑ v, r v = κ) (hin : ∀ h, (F.filter (·.2 = h)).card + r h ≤ κ + 3) :
    ∃ F' : Finset (V × V), (∀ a ∈ F', a ∈ F ∨ a.swap ∈ F) ∧ (∀ a ∈ F', a.swap ∉ F') ∧
      ∀ S T W : Finset V, T.Nonempty → Disjoint S T → Disjoint S W → Disjoint T W → S ∪ T ∪ W = univ →
        (∀ s ∈ S, ∀ t ∈ T, (s, t) ∉ F') → κ ≤ ∑ v ∈ T, r v + 5 * W.card := by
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
  -- at most four arcs entering `h` are reversed
  have hrev : ∀ h : V, (univ.filter fun a : F => a.1.2 = h ∧ (f a).1 ≠ h).card ≤ 4 := by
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
    have := hin h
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
    have c3 : (W.biUnion fun h => univ.filter fun a : F => a.1.2 = h ∧ (f a).1 ≠ h).card ≤ W.card * 4 :=
      card_biUnion_le_card_mul _ _ _ fun h _ => hrev h
    have c4 : (univ.filter fun a : F => Ind T W a.1).card ≤ (F.filter (Ind T W)).card :=
      Finset.card_le_card_of_injOn (fun a => a.1) (fun a ha => mem_filter.mpr ⟨a.2, (mem_filter.mp ha).2⟩)
        (fun a _ b _ h => Subtype.ext h)
    have c5 := hF.count T W hT hTW
    rw [hslot] at c2
    have h5 : ∑ v ∈ T, (κ - r v) + ∑ v ∈ T, r v = T.card * κ := by
      rw [← sum_add_distrib, sum_congr rfl (fun v _ => Nat.sub_add_cancel (by have := hr1 v; omega : r v ≤ κ))]
      simp
    unfold bf at c5
    zify at c2 c3 c4 h5 ⊢
    linarith

/-- Two reoriented bases, the second one reversed, together form a strongly connected digraph. -/
theorem strong_of_two {c κ : ℕ} (hκ : 10 * (c - 1) < κ) (hn : c < Fintype.card V) (r : V → ℕ) (hr : ∑ v, r v ≤ κ)
    {F₁ F₂ : Finset (V × V)}
    (h₁ : ∀ S T W : Finset V, T.Nonempty → Disjoint S T → Disjoint S W → Disjoint T W → S ∪ T ∪ W = univ →
        (∀ s ∈ S, ∀ t ∈ T, (s, t) ∉ F₁) → κ ≤ ∑ v ∈ T, r v + 5 * W.card)
    (h₂ : ∀ S T W : Finset V, T.Nonempty → Disjoint S T → Disjoint S W → Disjoint T W → S ∪ T ∪ W = univ →
        (∀ s ∈ S, ∀ t ∈ T, (s, t) ∉ F₂) → κ ≤ ∑ v ∈ T, r v + 5 * W.card) :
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
  omega

/-- Strong connectivity is monotone in the arc set. -/
theorem IsStronglyKConnected.mono {D D' : V → V → Prop} {c : ℕ} (h : IsStronglyKConnected D c) (hD : ∀ u v, D u v → D' u v) :
    IsStronglyKConnected D' c := by
  refine ⟨h.1, fun W hW u v hu hv => ?_⟩
  induction h.2 W hW u v hu hv with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact (ih hab.2.1).tail ⟨hD _ _ hab.1, hab.2⟩

/-- **Packing version, different connectivities.** A `k`-connected graph with `k > ∑ (60 cᵢ - 54)`, all `cᵢ ≥ 2`, has an orientation that
contains pairwise arc-disjoint spanning subdigraphs `Dᵢ`, where `Dᵢ` is strongly `cᵢ`-connected. -/
theorem orientation_packing_multi (G : SimpleGraph V) {l k : ℕ} (c : Fin l → ℕ) (hc : ∀ i, 2 ≤ c i) (hk : ∑ i, (60 * c i - 54) < k)
    (hG : IsKConnected G k) :
    ∃ (D : V → V → Prop) (E : Fin l → V → V → Prop), IsOrientation G D ∧
      (∀ i, (∀ u v, E i u v → D u v) ∧ IsStronglyKConnected (E i) (c i)) ∧ ∀ i j, i ≠ j → ∀ u v, E i u v → ¬ E j u v := by
  classical
  have hn : k < Fintype.card V := hG.1
  have hci : ∀ i, 60 * c i - 54 < k := fun i =>
    (single_le_sum (f := fun i => 60 * c i - 54) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_lt hk
  have hR : ∀ i, ∃ R : Finset V, R.card = 10 * c i - 9 := fun i => by
    obtain ⟨R, -, hR⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := 10 * c i - 9)
      (by have := hci i; have := hc i; rw [card_univ]; omega)
    exact ⟨R, hR⟩
  choose R hR using hR
  let r : Fin l → V → ℕ := fun i v => if v ∈ R i then 1 else 0
  have hr1 : ∀ i v, r i v ≤ 1 := fun i v => by simp only [r]; split_ifs <;> omega
  have hr : ∀ i, ∑ v, r i v = 10 * c i - 9 := fun i => by simp [r, hR]
  have hsum : 3 * ∑ p : Fin l × Bool, (10 * c p.1 - 9) < k := by
    refine lt_of_eq_of_lt ?_ hk
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have := hc i
    simp only [Fintype.sum_bool]
    omega
  obtain ⟨B, hB, hBin, hBd⟩ := exists_bases (G := G) (k := k) (ι := Fin l × Bool) (fun p => 10 * c p.1 - 9)
    (fun p => by have := hc p.1; show 1 ≤ 10 * c p.1 - 9; omega) hsum hG (fun p => r p.1) (fun p => hr1 p.1) (fun p => (hr p.1).le)
  have hre := fun p : Fin l × Bool => reorient (by have := hc p.1; omega : 2 ≤ 10 * c p.1 - 9) (hB p) (r p.1) (hr1 p.1) (hr p.1) (hBin p)
  choose B' hB1 hB2 hB3 using hre
  -- an edge is used at most once
  have huse : ∀ p q u v, (u, v) ∈ B' p → ((u, v) ∈ B' q ∨ (v, u) ∈ B' q) → p = q := by
    intro p q u v hp hq
    by_contra hpq
    have hq' : (u, v) ∈ B q ∨ (v, u) ∈ B q := by
      rcases hq with h | h <;> have := hB1 q _ h <;> simp only [Prod.swap_prod_mk] at this <;> tauto
    rcases hB1 p _ hp with h | h
    · have := hBd p q hpq _ h
      simp only [Prod.swap_prod_mk] at this; tauto
    · have := hBd p q hpq _ h
      simp only [Prod.swap_prod_mk] at this; tauto
  have hadj : ∀ p u v, (u, v) ∈ B' p → G.Adj u v := by
    intro p u v h
    rcases hB1 p _ h with h | h
    · exact (hB p).adj _ h
    · exact ((hB p).adj _ h).symm
  let E : Fin l → V → V → Prop := fun i u v => (u, v) ∈ B' (i, false) ∨ (v, u) ∈ B' (i, true)
  have hEadj : ∀ i u v, E i u v → G.Adj u v := by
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
  let e := Fintype.equivFin V
  refine ⟨fun u v => (∃ i, E i u v) ∨ (G.Adj u v ∧ (¬ ∃ i, E i v u) ∧ e u < e v), E, ⟨?_, ?_⟩, ?_, ?_⟩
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
  · intro i
    refine ⟨fun u v h => Or.inl ⟨i, h⟩, ?_⟩
    have := hc i
    have := hci i
    exact strong_of_two (κ := 10 * c i - 9) (by omega) (by omega) (r i) (hr i).le (hB3 (i, false)) (hB3 (i, true))
  · intro i j hij u v h h'
    exact hij (hE1 i j u v h h')

/-- **Packing version.** A `k`-connected graph with `k > (60c - 54) l`, `c ≥ 2`, has an orientation that contains `l` pairwise arc-disjoint
strongly `c`-connected spanning subdigraphs. -/
theorem orientation_packing (G : SimpleGraph V) {c l k : ℕ} (hc : 2 ≤ c) (hk : (60 * c - 54) * l < k) (hG : IsKConnected G k) :
    ∃ (D : V → V → Prop) (E : Fin l → V → V → Prop), IsOrientation G D ∧
      (∀ i, (∀ u v, E i u v → D u v) ∧ IsStronglyKConnected (E i) c) ∧ ∀ i j, i ≠ j → ∀ u v, E i u v → ¬ E j u v := by
  refine orientation_packing_multi G (fun _ => c) (fun _ => hc) ?_ hG
  simpa [mul_comm] using hk

/-- **A linear bound in Thomassen's conjecture.** Every `k`-connected graph with `k ≥ 60c - 53` has a strongly `c`-connected orientation. -/
theorem orientation_linear (G : SimpleGraph V) {c k : ℕ} (hc : 2 ≤ c) (hk : 60 * c ≤ k + 53) (hG : IsKConnected G k) :
    ∃ D : V → V → Prop, IsOrientation G D ∧ IsStronglyKConnected D c := by
  obtain ⟨D, E, hD, hE, -⟩ := orientation_packing G (l := 1) hc (by omega) hG
  exact ⟨D, hD, (hE 0).2.mono (hE 0).1⟩

end Lin
