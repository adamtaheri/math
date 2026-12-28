import Packing.Good

/-! # The refinement sequence and the Exchange Lemma -/

open Finset

namespace Packing

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

theorem cls_le (H : ℕ → SimpleGraph V) (l : ℕ) (P : Finset (Finset V)) : cls H l P ≤ l := by
  classical
  unfold cls
  split_ifs with h
  · exact (Nat.find_spec h).1.le
  · exact le_rfl

theorem good_of_lt_cls {H : ℕ → SimpleGraph V} {l : ℕ} {P : Finset (Finset V)} {j : ℕ} (hj : j < cls H l P)
    {X : Finset V} (hX : X ∈ P) : Good (H j) X := by
  classical
  by_contra hn
  have hjl : j < l := lt_of_lt_of_le hj (cls_le H l P)
  have h : ∃ j, j < l ∧ ∃ X ∈ P, ¬ Good (H j) X := ⟨j, hjl, X, hX, hn⟩
  have h2 : cls H l P = Nat.find h := by
    unfold cls
    rw [dite_eq_left h]
  rw [h2] at hj
  exact Nat.find_min h hj ⟨hjl, X, hX, hn⟩

theorem not_good_cls {H : ℕ → SimpleGraph V} {l : ℕ} {P : Finset (Finset V)} (h : cls H l P < l) :
    ∃ X ∈ P, ¬ Good (H (cls H l P)) X := by
  classical
  by_cases h1 : ∃ j, j < l ∧ ∃ X ∈ P, ¬ Good (H j) X
  · have h2 : cls H l P = Nat.find h1 := by
      unfold cls
      rw [dite_eq_left h1]
    rw [h2]
    exact (Nat.find_spec h1).2
  · exfalso
    have h2 : cls H l P = l := by
      unfold cls
      rw [dite_eq_right h1]
    omega

theorem exch_le_cls {H : ℕ → SimpleGraph V} {l c : ℕ} {P : Finset (Finset V)} (hc : c ≤ l)
    (h : ∀ k < c, ∀ X ∈ P, Good (H k) X) : c ≤ cls H l P := by
  by_contra hn
  obtain ⟨X, hX, hbad⟩ := not_good_cls (H := H) (l := l) (P := P) (by omega)
  exact hbad (h _ (by omega) X hX)

theorem exch_step_lt {H : ℕ → SimpleGraph V} {l : ℕ} {P : Finset (Finset V)} (h : cls H l P < l)
    {D : Finset V} : D ∈ step H l P ↔ ∃ X ∈ P, D ∈ blocks (H (cls H l P)) X := by
  classical
  unfold step
  rw [ite_eq_left h]
  simp only [mem_biUnion]

theorem exch_step_eq {H : ℕ → SimpleGraph V} {l : ℕ} {P : Finset (Finset V)} (h : ¬ cls H l P < l) :
    step H l P = P := by
  classical
  unfold step
  rw [ite_eq_right h]

theorem fam_forest (hV : 2 ≤ Fintype.card V) (H : ℕ → SimpleGraph V) (l i : ℕ) : Forest (fam H l i) := by
  classical
  induction i with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro D hD
      have hD' : D = univ := by simpa [fam] using hD
      rw [hD', card_univ]; exact hV
    · intro S hS hne
      have : S = {univ} := by
        rcases subset_singleton_iff.1 (show S ⊆ {univ} from hS) with h | h
        · exact absurd h hne.ne_empty
        · exact h
      subst this
      simp
  | succ i ih =>
    show Forest (step H l (fam H l i))
    by_cases h : cls H l (fam H l i) < l
    · unfold step
      rw [ite_eq_left h]
      convert ih.biUnion (fun X => blocks (H (cls H l (fam H l i))) X) (fun X _ => blocks_forest _ X)
        (fun X _ D hD => (mem_blocks.1 hD).1)
    · rw [exch_step_eq h]; exact ih

theorem fam_refine (H : ℕ → SimpleGraph V) (l i : ℕ) : ∀ D ∈ fam H l (i + 1), ∃ X ∈ fam H l i, D ⊆ X := by
  intro D hD
  change D ∈ step H l (fam H l i) at hD
  by_cases h : cls H l (fam H l i) < l
  · obtain ⟨X, hX, hDX⟩ := (exch_step_lt h).1 hD
    exact ⟨X, hX, (mem_blocks.1 hDX).1⟩
  · rw [exch_step_eq h] at hD
    exact ⟨D, hD, Subset.refl D⟩

theorem fam_refine_le (H : ℕ → SimpleGraph V) (l : ℕ) {i i' : ℕ} (h : i ≤ i') :
    ∀ D ∈ fam H l i', ∃ X ∈ fam H l i, D ⊆ X := by
  induction i', h using Nat.le_induction with
  | base => exact fun D hD => ⟨D, hD, Subset.refl D⟩
  | succ n _ ih =>
    intro D hD
    obtain ⟨X, hX, hDX⟩ := fam_refine H l n D hD
    obtain ⟨Y, hY, hXY⟩ := ih X hX
    exact ⟨Y, hY, hDX.trans hXY⟩

/-- After the step with class `j`, class `j` is good on every member. -/
theorem good_step {H : ℕ → SimpleGraph V} {l i j : ℕ} (hj : j < l) (h : cls H l (fam H l i) = j) :
    ∀ X ∈ fam H l (i + 1), Good (H j) X := by
  intro D hD
  change D ∈ step H l (fam H l i) at hD
  obtain ⟨X, hX, hDX⟩ := (exch_step_lt (by omega)).1 hD
  rw [h] at hDX
  exact (mem_blocks.1 hDX).2.1

theorem exch_cov_ssubset (hV : 2 ≤ Fintype.card V) (H : ℕ → SimpleGraph V) (l i : ℕ)
    (h : cls H l (fam H l i) < l) : cov (fam H l (i + 1)) ⊂ cov (fam H l i) := by
  classical
  rw [ssubset_iff_of_subset]
  · obtain ⟨X, hX, hbad⟩ := not_good_cls h
    have hF := fam_forest hV H l i
    have h2 := hF.1 X hX
    unfold Good at hbad
    push Not at hbad
    obtain ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, hdis, hsub, hleft, hno⟩ := hbad h2
    have hne : a ≠ b := fun e => disjoint_left.1 hdis ha (e ▸ hb)
    have haX : a ∈ X := hsub (mem_union_left _ ha)
    have hbX : b ∈ X := hsub (mem_union_right _ hb)
    refine ⟨(a, b), ?_, ?_⟩
    · simp only [cov, mem_filter, mem_univ, true_and]
      exact ⟨hne, X, hX, haX, hbX⟩
    · simp only [cov, mem_filter, mem_univ, true_and]
      rintro ⟨-, D, hD, haD, hbD⟩
      obtain ⟨X', hX', hDX'⟩ := (exch_step_lt h).1 (show D ∈ step H l (fam H l i) from hD)
      obtain ⟨hDs, hDg, -⟩ := mem_blocks.1 hDX'
      have : X' = X := hF.eq_of_mem hX' hX hne (hDs haD) (hDs hbD) haX hbX
      subst this
      obtain ⟨x, hx, y, hy, hxy⟩ := hDg.2 (D ∩ A) (D ∩ B) ⟨a, mem_inter.2 ⟨haD, ha⟩⟩
        ⟨b, mem_inter.2 ⟨hbD, hb⟩⟩
        (disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right hdis))
        (union_subset inter_subset_left inter_subset_left)
        (le_trans (card_le_card (by
          intro z hz
          simp only [mem_sdiff, mem_union, mem_inter] at hz ⊢
          exact ⟨hDs hz.1, fun hh => hz.2 (hh.imp (fun p => ⟨hz.1, p⟩) (fun p => ⟨hz.1, p⟩))⟩)) hleft)
      exact hno x (mem_inter.1 hx).2 y (mem_inter.1 hy).2 hxy
  · intro e he
    simp only [cov, mem_filter, mem_univ, true_and] at he ⊢
    obtain ⟨hne, D, hD, h1, h2⟩ := he
    obtain ⟨X, hX, hDX⟩ := fam_refine H l i D hD
    exact ⟨hne, X, hX, hDX h1, hDX h2⟩

/-- After `len V` steps every class is good on every member. -/
theorem cls_len (hV : 2 ≤ Fintype.card V) (H : ℕ → SimpleGraph V) (l : ℕ) : cls H l (fam H l (len V)) = l := by
  have hstop : ∀ i, cls H l (fam H l i) = l → ∀ i', i ≤ i' → fam H l i' = fam H l i := by
    intro i hi i' hii'
    induction i', hii' using Nat.le_induction with
    | base => rfl
    | succ n _ ih =>
      show step H l (fam H l n) = _
      rw [ih]
      exact exch_step_eq (by omega)
  by_contra hne
  have hlt : ∀ i ≤ len V, cls H l (fam H l i) < l := by
    intro i hi
    refine lt_of_le_of_ne (cls_le _ _ _) fun h => hne ?_
    rw [hstop i h _ hi]; exact h
  have hcard : ∀ i ≤ len V + 1, (cov (fam H l i)).card + i ≤ len V := by
    intro i
    induction i with
    | zero =>
      intro _
      have := card_le_univ (cov (fam H l 0))
      rw [Fintype.card_prod] at this
      unfold len
      rw [pow_two]; omega
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := card_lt_card (exch_cov_ssubset hV H l i (hlt i (by omega)))
      omega
  have := hcard (len V + 1) le_rfl
  omega

theorem chunks_good (hV : 2 ≤ Fintype.card V) (H : ℕ → SimpleGraph V) (l : ℕ) {j : ℕ} (hj : j < l) :
    ∀ X ∈ chunks H l, Good (H j) X := by
  intro X hX
  exact good_of_lt_cls (P := fam H l (len V)) (by rw [cls_len hV]; exact hj) hX

/-- A colouring with a lexicographically largest key exists. -/
theorem exists_best (hV : 2 ≤ Fintype.card V) (G : SimpleGraph V) {l : ℕ} (hl : 0 < l) :
    ∃ χ : Sym2 V → Fin l, Best G χ := by
  classical
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let f : (Sym2 V → Fin l) → Lex (ℕ → ℕ ×ₗ ℕ) := fun χ => toLex fun i => toLex (key (col G χ) l i)
  obtain ⟨χ, hχ⟩ := Finite.exists_max f
  refine ⟨χ, fun χ' m heq hlt => ?_⟩
  refine absurd (hχ χ') (not_le.2 ?_)
  refine ⟨m, fun i hi => ?_, ?_⟩
  · show toLex (key (col G χ) l i) = toLex (key (col G χ') l i)
    rw [heq i hi]
  · show toLex (key (col G χ) l m) < toLex (key (col G χ') l m)
    rw [Prod.Lex.toLex_lt_toLex]
    exact hlt

/-! ### The Exchange Lemma for sequences of graphs -/

theorem exch_good_mono {H H' : SimpleGraph V} {X : Finset V}
    (h : ∀ x ∈ X, ∀ y ∈ X, H.Adj x y → H'.Adj x y) (hX : Good H X) : Good H' X := by
  refine ⟨hX.1, fun A B hA hB hd hs hc => ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hX.2 A B hA hB hd hs hc
  exact ⟨a, ha, b, hb, h a (hs (mem_union_left _ ha)) b (hs (mem_union_right _ hb)) hab⟩

theorem exch_blocks_congr {H H' : SimpleGraph V} {X : Finset V}
    (h : ∀ x ∈ X, ∀ y ∈ X, (H.Adj x y ↔ H'.Adj x y)) : blocks H X = blocks H' X := by
  have hg : ∀ Y ⊆ X, (Good H Y ↔ Good H' Y) := fun Y hY =>
    ⟨exch_good_mono fun x hx y hy => (h x (hY hx) y (hY hy)).1,
      exch_good_mono fun x hx y hy => (h x (hY hx) y (hY hy)).2⟩
  ext Y
  rw [mem_blocks, mem_blocks]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (hg Y h1).1 h2, fun Z hZ hZg => h3 Z hZ ((hg Z hZ).2 hZg)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (hg Y h1).2 h2, fun Z hZ hZg => h3 Z hZ ((hg Z hZ).1 hZg)⟩

theorem exch_good_of_blocks {H H' : SimpleGraph V} {X : Finset V} (h : blocks H X = blocks H' X)
    (hX : Good H X) : Good H' X := by
  have : X ∈ blocks H' X := by
    rw [← h, blocks_eq_singleton hX]; exact mem_singleton_self X
  exact (mem_blocks.1 this).2.1

/-- Deleting `uv` changes no block on any member of `P` if `u, v` stay in a common good set inside a member. -/
theorem exch_same {P : Finset (Finset V)} (hP : Forest P) {K K' : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (hK : K = K'.deleteEdges {s(u, v)}) {W X : Finset V} (hW : Good K W) (hu : u ∈ W) (hv : v ∈ W) (hWX : W ⊆ X)
    (hX : X ∈ P) : ∀ Y ∈ P, blocks K Y = blocks K' Y := by
  intro Y hY
  subst hK
  by_cases h : u ∈ Y ∧ v ∈ Y
  · have : Y = X := hP.eq_of_mem hY hX huv h.1 h.2 (hWX hu) (hWX hv)
    subst this
    exact blocks_deleteEdge hW hu hv hWX
  · refine exch_blocks_congr fun x hx y hy => ?_
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨fun h => h.1, fun hxy => ⟨hxy, fun he => h ?_⟩⟩
    rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 he) with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · subst e1; subst e2; exact ⟨hx, hy⟩
    · subst e1; subst e2; exact ⟨hy, hx⟩

theorem exch_cls_step {H H' : ℕ → SimpleGraph V} {l : ℕ} {P : Finset (Finset V)}
    (h : ∀ k ≤ cls H l P, ∀ X ∈ P, blocks (H' k) X = blocks (H k) X) :
    cls H' l P = cls H l P ∧ step H' l P = step H l P := by
  have h1 : cls H l P ≤ cls H' l P := exch_le_cls (cls_le _ _ _) fun k hk X hX =>
    exch_good_of_blocks (h k hk.le X hX).symm (good_of_lt_cls hk hX)
  have h2 : cls H' l P = cls H l P := by
    refine le_antisymm ?_ h1
    by_contra hlt
    have hl := cls_le H' l P
    obtain ⟨X, hX, hbad⟩ := not_good_cls (H := H) (l := l) (P := P) (by omega)
    exact hbad (exch_good_of_blocks (h _ le_rfl X hX) (good_of_lt_cls (H := H') (l := l) (P := P) (by omega) hX))
  refine ⟨h2, ?_⟩
  by_cases hc : cls H l P < l
  · ext D
    rw [exch_step_lt hc, exch_step_lt (by omega), h2]
    constructor
    · rintro ⟨X, hX, hD⟩; exact ⟨X, hX, by rwa [← h _ le_rfl X hX]⟩
    · rintro ⟨X, hX, hD⟩; exact ⟨X, hX, by rwa [h _ le_rfl X hX]⟩
  · rw [exch_step_eq hc, exch_step_eq (by omega)]

/-- Exchange Lemma for abstract sequences: `H'` arises from `H` by moving the edge `uv` from class `j` to class `c`. -/
theorem exch_abstract (hV : 2 ≤ Fintype.card V) {H H' : ℕ → SimpleGraph V} {l j c a m : ℕ} {u v : V}
    (hcl : c < l) (hcm : cls H l (fam H l m) = c) (huv : u ≠ v)
    (hj : H' j = (H j).deleteEdges {s(u, v)}) (hc : H c = (H' c).deleteEdges {s(u, v)})
    (hadj : (H' c).Adj u v) (hother : ∀ k, k ≠ j → k ≠ c → H' k = H k)
    (hin : ∃ X ∈ fam H l m, u ∈ X ∧ v ∈ X) (hout : ¬ ∃ X ∈ fam H l (m + 1), u ∈ X ∧ v ∈ X)
    {A : Finset V} (hA : A ∈ fam H l a)
    (hlow : ∀ i, a < i → i ≤ m → cls H l (fam H l i) < j)
    {Z : Finset V} (hZA : Z ⊆ A) (huZ : u ∈ Z) (hvZ : v ∈ Z) (hZ : Good (H' j) Z) :
    (∀ i < m, key H' l i = key H l i) ∧
      ((key H l m).1 < (key H' l m).1 ∨
        ((key H l m).1 = (key H' l m).1 ∧ (key H l m).2 < (key H' l m).2)) := by
  classical
  -- the member of level `i ≤ m` containing `u, v`
  have hmem : ∀ i ≤ m, ∃ X ∈ fam H l i, u ∈ X ∧ v ∈ X := by
    intro i hi
    obtain ⟨X, hX, hu, hv⟩ := hin
    obtain ⟨Y, hY, hXY⟩ := fam_refine_le H l hi X hX
    exact ⟨Y, hY, hXY hu, hXY hv⟩
  -- class `j` is unchanged as long as it is consulted
  have hjsame : ∀ i ≤ m, j ≤ cls H l (fam H l i) → ∀ Y ∈ fam H l i, blocks (H' j) Y = blocks (H j) Y := by
    intro i hi hji
    have hia : i ≤ a := by
      by_contra hn
      have := hlow i (by omega) hi
      omega
    obtain ⟨X, hX, hAX⟩ := fam_refine_le H l hia A hA
    exact exch_same (fam_forest hV H l i) huv hj hZ huZ hvZ (hZA.trans hAX) hX
  -- class `c` only gains
  have hmono : H c ≤ H' c := by
    rw [hc]; exact SimpleGraph.deleteEdges_le _
  have hlevel : ∀ i < m, ∀ k ≤ cls H l (fam H l i), ∀ Y ∈ fam H l i, blocks (H' k) Y = blocks (H k) Y := by
    intro i hi k hk
    by_cases hkj : k = j
    · subst hkj; exact hjsame i hi.le hk
    by_cases hkc : k = c
    · subst hkc
      rcases lt_or_eq_of_le hk with hlt | heq
      · intro Y hY
        have hg : Good (H k) Y := good_of_lt_cls hlt hY
        rw [blocks_eq_singleton hg, blocks_eq_singleton (hg.mono hmono)]
      · obtain ⟨W, hW, hu, hv⟩ := hmem (i + 1) hi
        obtain ⟨X, hX, hWX⟩ := fam_refine H l i W hW
        have hWg : Good (H k) W := good_step hcl heq.symm W hW
        intro Y hY
        exact (exch_same (fam_forest hV H l i) huv hc hWg hu hv hWX hX Y hY).symm
    · intro Y _
      rw [hother k hkj hkc]
  have hfam : ∀ i ≤ m, fam H' l i = fam H l i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      show step H' l (fam H' l i) = step H l (fam H l i)
      rw [ih (by omega)]
      exact (exch_cls_step (hlevel i (by omega))).2
  refine ⟨fun i hi => ?_, ?_⟩
  · unfold key
    rw [hfam (i + 1) hi, hfam i hi.le, (exch_cls_step (hlevel i hi)).1]
  · show cls H l (fam H l m) < cls H' l (fam H' l m) ∨ (cls H l (fam H l m) = cls H' l (fam H' l m) ∧
      (cov (step H l (fam H l m))).card < (cov (step H' l (fam H' l m))).card)
    rw [hfam m le_rfl]
    have hge : cls H l (fam H l m) ≤ cls H' l (fam H l m) := by
      refine exch_le_cls (cls_le _ _ _) fun k hk X hX => ?_
      have hg : Good (H k) X := good_of_lt_cls hk hX
      by_cases hkj : k = j
      · subst hkj
        exact exch_good_of_blocks (hjsame m le_rfl hk.le X hX).symm hg
      · rw [hother k hkj (by omega)]; exact hg
    rcases lt_or_eq_of_le hge with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, card_lt_card ?_⟩
      have hl1 : cls H l (fam H l m) < l := by omega
      have hl2 : cls H' l (fam H l m) < l := by omega
      rw [ssubset_iff_of_subset]
      · refine ⟨(u, v), ?_, ?_⟩
        · simp only [cov, mem_filter, mem_univ, true_and]
          obtain ⟨X, hX, hu, hv⟩ := hin
          obtain ⟨D, hD, hsub⟩ := exists_block (H := H' c) (X := X) (Y := {u, v})
            (by intro x hx; rcases mem_insert.1 hx with h | h
                · rw [h]; exact hu
                · rw [mem_singleton.1 h]; exact hv) (good_pair hadj)
          refine ⟨huv, D, (exch_step_lt hl2).2 ⟨X, hX, ?_⟩, hsub (by simp), hsub (by simp)⟩
          rw [← heq, hcm]; exact hD
        · simp only [cov, mem_filter, mem_univ, true_and]
          rintro ⟨-, D, hD, h1, h2⟩
          exact hout ⟨D, hD, h1, h2⟩
      · intro e he
        simp only [cov, mem_filter, mem_univ, true_and] at he ⊢
        obtain ⟨hne, D, hD, h1, h2⟩ := he
        obtain ⟨X, hX, hDX⟩ := (exch_step_lt hl1).1 hD
        rw [hcm] at hDX
        obtain ⟨hDs, hDg, -⟩ := mem_blocks.1 hDX
        obtain ⟨E, hE, hDE⟩ := exists_block hDs (hDg.mono hmono)
        refine ⟨hne, E, (exch_step_lt hl2).2 ⟨X, hX, ?_⟩, hDE h1, hDE h2⟩
        rw [← heq, hcm]; exact hE

/-- **Exchange Lemma.** Let `χ` be best, `uv` an edge of class `j` that lies inside a member of `fam m` but inside no member of
`fam (m+1)`, let `a ≤ m`, let `A ∈ fam a` contain `u` and `v`, and let every step strictly between `a` and `m+1` use a class `< j`.
Then `u` and `v` lie in no common good set of class `j` minus the edge `uv` inside `A`. -/
theorem exchange (hV : 2 ≤ Fintype.card V) (G : SimpleGraph V) {l : ℕ} (χ : Sym2 V → Fin l) (hχ : Best G χ)
    {j a m : ℕ} {u v : V} (huv : (col G χ j).Adj u v) (ham : a ≤ m)
    (hin : ∃ X ∈ fam (col G χ) l m, u ∈ X ∧ v ∈ X) (hout : ¬ ∃ X ∈ fam (col G χ) l (m + 1), u ∈ X ∧ v ∈ X)
    {A : Finset V} (hA : A ∈ fam (col G χ) l a) (huA : u ∈ A) (hvA : v ∈ A)
    (hc : ∀ i, a < i → i ≤ m → cls (col G χ) l (fam (col G χ) l i) < j)
    {Z : Finset V} (hZA : Z ⊆ A) (huZ : u ∈ Z) (hvZ : v ∈ Z) :
    ¬ Good ((col G χ j).deleteEdges {s(u, v)}) Z := by
  classical
  intro hZ
  obtain ⟨c, hcm⟩ : ∃ c, cls (col G χ) l (fam (col G χ) l m) = c := ⟨_, rfl⟩
  have hcl : c < l := by
    by_contra hn
    apply hout
    have : fam (col G χ) l (m + 1) = fam (col G χ) l m := exch_step_eq (by omega)
    rw [this]; exact hin
  have hne : u ≠ v := huv.ne
  have hcj : j ≠ c := by
    intro e
    obtain ⟨X, hX, hu, hv⟩ := hin
    obtain ⟨D, hD, hsub⟩ := exists_block (H := col G χ j) (X := X) (Y := {u, v})
      (by intro x hx; rcases mem_insert.1 hx with h | h
          · rw [h]; exact hu
          · rw [mem_singleton.1 h]; exact hv) (good_pair huv)
    refine hout ⟨D, (exch_step_lt (by omega)).2 ⟨X, hX, ?_⟩, hsub (by simp), hsub (by simp)⟩
    rw [hcm, ← e]; exact hD
  let χ' : Sym2 V → Fin l := fun e => if e = s(u, v) then ⟨c, hcl⟩ else χ e
  have hχ'1 : χ' s(u, v) = ⟨c, hcl⟩ := ite_eq_left rfl
  have hχ'2 : ∀ e, e ≠ s(u, v) → χ' e = χ e := fun e he => ite_eq_right he
  have hχj : (χ s(u, v) : ℕ) = j := huv.2
  have h1 : col G χ' j = (col G χ j).deleteEdges {s(u, v)} := by
    ext x y
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    show (G.Adj x y ∧ (χ' s(x, y) : ℕ) = j) ↔ (G.Adj x y ∧ (χ s(x, y) : ℕ) = j) ∧ _
    by_cases he : s(x, y) = s(u, v)
    · rw [he, hχ'1]
      constructor
      · rintro ⟨-, h⟩; exact absurd h.symm hcj
      · rintro ⟨-, h⟩; exact absurd rfl h
    · rw [hχ'2 _ he]
      exact ⟨fun h => ⟨h, he⟩, fun h => h.1⟩
  have h2 : col G χ c = (col G χ' c).deleteEdges {s(u, v)} := by
    ext x y
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    show (G.Adj x y ∧ (χ s(x, y) : ℕ) = c) ↔ (G.Adj x y ∧ (χ' s(x, y) : ℕ) = c) ∧ _
    by_cases he : s(x, y) = s(u, v)
    · rw [he]
      constructor
      · rintro ⟨-, h⟩; exact absurd (hχj.symm.trans h) hcj
      · rintro ⟨-, h⟩; exact absurd rfl h
    · rw [hχ'2 _ he]
      exact ⟨fun h => ⟨h, he⟩, fun h => h.1⟩
  have h3 : (col G χ' c).Adj u v := ⟨huv.1, by rw [hχ'1]⟩
  have h4 : ∀ k, k ≠ j → k ≠ c → col G χ' k = col G χ k := by
    intro k hkj hkc
    ext x y
    show (G.Adj x y ∧ (χ' s(x, y) : ℕ) = k) ↔ (G.Adj x y ∧ (χ s(x, y) : ℕ) = k)
    by_cases he : s(x, y) = s(u, v)
    · rw [he, hχ'1, hχj]
      constructor
      · rintro ⟨-, h⟩; exact absurd h.symm hkc
      · rintro ⟨-, h⟩; exact absurd h.symm hkj
    · rw [hχ'2 _ he]
  obtain ⟨hk1, hk2⟩ := exch_abstract hV hcl hcm hne h1 h2 h3 h4 hin hout hA hc hZA huZ hvZ
    (by rw [h1]; exact hZ)
  exact hχ χ' m hk1 hk2

end Packing
