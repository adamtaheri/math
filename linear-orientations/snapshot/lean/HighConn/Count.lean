import HighConn.System
import HighConn.LemmaK

/-! # Counting the edges outside the members of `R_s` -/

open Finset Packing

namespace HighConn

variable {V : Type*} [Fintype V] [DecidableEq V] {c M m N : ℕ} {G : SimpleGraph V} {χ : Sym2 V → Fin (m + N + 1)}

theorem cnt_mem_Eo {G : SimpleGraph V} {F : Finset (Finset V)} {e : V × V} :
    e ∈ Eo G F ↔ G.Adj e.1 e.2 ∧ ¬ ∃ D ∈ F, e.1 ∈ D ∧ e.2 ∈ D := by
  simp [Eo]

/-- Double counting: sums over the members, vertex by vertex. -/
theorem cnt_sum_swap (S : Finset (Finset V)) (P : V → Finset V → Prop) [∀ x U, Decidable (P x U)] :
    ∑ U ∈ S, (U.filter fun x => P x U).card = ∑ x : V, (S.filter fun U => x ∈ U ∧ P x U).card := by
  have h1 : ∀ U ∈ S, (U.filter fun x => P x U).card = ∑ x : V, if x ∈ U ∧ P x U then 1 else 0 := by
    intro U _
    rw [← card_filter]
    congr 1
    ext x
    simp
  rw [sum_congr rfl h1, sum_comm]
  exact sum_congr rfl fun x _ => (card_filter _ _).symm

/-- The excess multiplicity of the vertices in members. -/
theorem cnt_share (hc : 1 ≤ c) {R : SimpleGraph V} :
    ∑ x : V, (((members c M R).filter fun U => x ∈ U).card - 1) ≤ (c - 1) * (members c M R).card := by
  rcases (members c M R).eq_empty_or_nonempty with h0 | hne
  · simp [h0]
  have h := members_sum_card hc (Subset.refl (members c M R)) hne
  have h1 := cnt_sum_swap (members c M R) (fun _ _ => True)
  simp only [and_true, filter_true] at h1
  have h2 : ((members c M R).biUnion id).card = ∑ x : V, min 1 ((members c M R).filter fun U => x ∈ U).card := by
    have : (members c M R).biUnion id = univ.filter fun x => ((members c M R).filter fun U => x ∈ U).Nonempty := by
      ext x
      simp [Finset.Nonempty]
    rw [this, card_filter]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · have := hx.card_pos
      omega
    · rw [not_nonempty_iff_eq_empty.1 hx]; rfl
  have h3 : ∑ x : V, ((members c M R).filter fun U => x ∈ U).card =
      ∑ x : V, (((members c M R).filter fun U => x ∈ U).card - 1) +
        ∑ x : V, min 1 ((members c M R).filter fun U => x ∈ U).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by omega
  omega

/-! ### Lower bound -/

theorem cnt_lower_arith {M k u r : ℕ} (hMu : M ≤ u) (huk : u ≤ k) (hru : r ≤ u) :
    M * k ≤ M * (r * (k + 1 - u)) + k * (u - r) := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le huk
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hru
  have h1 : r + t + w + 1 - (r + t) = w + 1 := by omega
  have h2 : r + t - r = t := by omega
  rw [h1, h2]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · nlinarith [Nat.mul_le_mul_right (0 + t + w) hMu]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hr
    have h3 : M * t ≤ (1 + r + t + w) * t := Nat.mul_le_mul_right t (by omega)
    nlinarith [Nat.zero_le (M * (r * w))]

/-- Edges leaving `U` from vertices outside `T`. -/
theorem cnt_leave {k : ℕ} (hMk : M ≤ k) (hG : IsKConnected G k) [DecidableRel G.Adj] {U T : Finset V} (hU : U ≠ univ)
    (hMU : M ≤ U.card) (hT : T ⊆ U) :
    M * k ≤ M * (((U \ T) ×ˢ Uᶜ).filter fun e => G.Adj e.1 e.2).card + k * T.card := by
  have hTU := card_le_card hT
  rcases le_total k U.card with hkU | hkU
  · set C := U.filter fun x => ∃ y ∈ Uᶜ, G.Adj x y with hC
    have hCk : k ≤ C.card := by
      rcases (U \ C).eq_empty_or_nonempty with h0 | hne
      · exact hkU.trans (card_le_card (sdiff_eq_empty_iff_subset.1 h0))
      · have hCU : C ⊆ U := filter_subset _ _
        have h := hG.cut (S := U \ C) (T := Uᶜ) (W := C) hne
          (ne_empty_iff_nonempty.1 fun h => hU (compl_eq_empty_iff _ |>.1 h))
          (disjoint_left.2 fun x hx hx' => (mem_compl.1 hx') (mem_sdiff.1 hx).1)
          sdiff_disjoint
          (disjoint_left.2 fun x hx hx' => (mem_compl.1 hx) (hCU hx'))
          (by
            ext x
            simp only [mem_union, mem_sdiff, mem_compl, mem_univ, iff_true]
            tauto)
        have h0 : ((U \ C) ×ˢ Uᶜ).filter (fun e => G.Adj e.1 e.2) = ∅ := by
          refine filter_eq_empty_iff.2 fun e he hadj => ?_
          obtain ⟨h1, h2⟩ := mem_product.1 he
          exact (mem_sdiff.1 h1).2 (mem_filter.2 ⟨(mem_sdiff.1 h1).1, e.2, h2, hadj⟩)
        rw [h0, card_empty] at h
        omega
    have h1 : (C \ T).card ≤ (((U \ T) ×ˢ Uᶜ).filter fun e => G.Adj e.1 e.2).card := by
      refine (card_le_card (t := (((U \ T) ×ˢ Uᶜ).filter fun e => G.Adj e.1 e.2).image Prod.fst) ?_).trans card_image_le
      intro x hx
      obtain ⟨hxC, hxT⟩ := mem_sdiff.1 hx
      obtain ⟨hxU, y, hy, hxy⟩ := mem_filter.1 hxC
      exact mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨mem_sdiff.2 ⟨hxU, hxT⟩, hy⟩, hxy⟩, rfl⟩
    have h2 : C.card ≤ (C \ T).card + T.card := by
      have := le_card_sdiff T C
      omega
    calc M * k ≤ M * ((((U \ T) ×ˢ Uᶜ).filter fun e => G.Adj e.1 e.2).card + T.card) := Nat.mul_le_mul_left _ (by omega)
      _ = M * (((U \ T) ×ˢ Uᶜ).filter fun e => G.Adj e.1 e.2).card + M * T.card := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hMk) _
  · have h1 : (U \ T).card * (k + 1 - U.card) ≤ (((U \ T) ×ˢ Uᶜ).filter fun e => G.Adj e.1 e.2).card := by
      have h2 : (((U \ T) ×ˢ Uᶜ).filter fun e => G.Adj e.1 e.2).card = ∑ x ∈ U \ T, (Uᶜ.filter fun y => G.Adj x y).card := by
        rw [card_filter, sum_product]
        exact sum_congr rfl fun x _ => (card_filter _ _).symm
      rw [h2, ← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun x hx => ?_
      have hxU := (mem_sdiff.1 hx).1
      have h3 := hG.le_degree x
      have h4 : (univ.filter fun w => G.Adj x w) ⊆ (Uᶜ.filter fun y => G.Adj x y) ∪ U.erase x := by
        intro y hy
        have hxy := (mem_filter.1 hy).2
        by_cases hyU : y ∈ U
        · exact mem_union_right _ (mem_erase.2 ⟨hxy.ne', hyU⟩)
        · exact mem_union_left _ (mem_filter.2 ⟨mem_compl.2 hyU, hxy⟩)
      have h5 := (card_le_card h4).trans (card_union_le _ _)
      rw [card_erase_of_mem hxU] at h5
      have := card_pos.2 ⟨x, hxU⟩
      omega
    have h6 : (U \ T).card = U.card - T.card := card_sdiff_of_subset hT
    have h7 := cnt_lower_arith hMU hkU (r := (U \ T).card) (by omega)
    have h8 : U.card - (U \ T).card = T.card := by omega
    rw [h8] at h7
    exact h7.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h1) _)

/-- Lower bound (ordered pairs), for any graph `R` on the vertices of a `k`-connected graph `G`. -/
theorem lower (hc : 1 ≤ c) (hM : 2 * c ≤ M) {k : ℕ} (hMk : M ≤ k) (hG : IsKConnected G k) (R : SimpleGraph V)
    (huniv : univ ∉ members c M R) :
    M * (k * q c M R) ≤ M * (Eo G (members c M R)).card + k * (2 * (c - 1) * q c M R) := by
  classical
  set F := members c M R with hF
  set T : Finset V → Finset V := fun U => U.filter fun x => 2 ≤ (F.filter fun U => x ∈ U).card with hT
  set P : Finset V → Finset (V × V) := fun U => ((U \ T U) ×ˢ Uᶜ).filter fun e => G.Adj e.1 e.2 with hP
  set L : Finset (V × V) := ((loose F univ) ×ˢ (univ : Finset V)).filter fun e => G.Adj e.1 e.2 with hL
  -- vertices of `U` outside `T U` lie in no other member
  have huniq : ∀ U ∈ F, ∀ x ∈ U \ T U, ∀ D ∈ F, x ∈ D → D = U := by
    intro U hU x hx D hD hxD
    obtain ⟨hxU, hxT⟩ := mem_sdiff.1 hx
    by_contra hne
    refine hxT (mem_filter.2 ⟨hxU, ?_⟩)
    rw [← card_pair hne]
    refine card_le_card fun Y hY => ?_
    rcases mem_insert.1 hY with rfl | h
    · exact mem_filter.2 ⟨hD, hxD⟩
    · rw [mem_singleton.1 h]; exact mem_filter.2 ⟨hU, hxU⟩
  have hPE : F.biUnion P ⊆ Eo G F := by
    intro e he
    obtain ⟨U, hU, he⟩ := mem_biUnion.1 he
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    obtain ⟨h3, h4⟩ := mem_product.1 h1
    refine cnt_mem_Eo.2 ⟨h2, ?_⟩
    rintro ⟨D, hD, h5, h6⟩
    rw [huniq U hU _ h3 D hD h5] at h6
    exact mem_compl.1 h4 h6
  have hLE : L ⊆ Eo G F := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    refine cnt_mem_Eo.2 ⟨h2, ?_⟩
    rintro ⟨D, hD, h5, -⟩
    exact (mem_filter.1 (mem_product.1 h1).1).2 D hD h5
  have hdisj : Disjoint (F.biUnion P) L := by
    refine disjoint_left.2 fun e he he' => ?_
    obtain ⟨U, hU, he⟩ := mem_biUnion.1 he
    exact (mem_filter.1 (mem_product.1 (mem_filter.1 he').1).1).2 U hU
      (mem_sdiff.1 (mem_product.1 (mem_filter.1 he).1).1).1
  have hcardP : (F.biUnion P).card = ∑ U ∈ F, (P U).card := by
    refine card_biUnion fun U hU U' hU' hne => disjoint_left.2 fun e he he' => hne ?_
    exact (huniq U' hU' _ (mem_product.1 (mem_filter.1 he').1).1 U hU
      (mem_sdiff.1 (mem_product.1 (mem_filter.1 he).1).1).1)
  have hcardE : ∑ U ∈ F, (P U).card + L.card ≤ (Eo G F).card := by
    rw [← hcardP, ← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset hPE hLE)
  have hLk : (loose F univ).card * k ≤ L.card := by
    rw [hL, card_filter, sum_product, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun x _ => ?_
    rw [← card_filter]
    exact hG.le_degree x
  have hPk : F.card * (M * k) ≤ M * ∑ U ∈ F, (P U).card + k * ∑ U ∈ F, (T U).card := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun U hU => ?_
    exact cnt_leave hMk hG (fun h => huniv (h ▸ hU)) (mem_members.1 hU).1 (filter_subset _ _)
  have hTs : ∑ U ∈ F, (T U).card ≤ 2 * ((c - 1) * F.card) := by
    have hsh := cnt_share (M := M) (R := R) hc
    rw [← hF] at hsh
    refine le_trans ?_ (Nat.mul_le_mul_left 2 hsh)
    rw [hT, cnt_sum_swap F (fun x _ => 2 ≤ (F.filter fun U => x ∈ U).card), mul_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : 2 ≤ (F.filter fun U => x ∈ U).card
    · simp only [hx, and_true]
      omega
    · simp [hx]
  have hq : q c M R = F.card + (loose F univ).card := rfl
  rw [hq]
  have h1 := Nat.mul_le_mul_left M hcardE
  have h2 := Nat.mul_le_mul_left M hLk
  have h3 := Nat.mul_le_mul_left k hTs
  have h4 : 0 ≤ k * (2 * (c - 1) * (loose F univ).card) := Nat.zero_le _
  nlinarith

/-! ### Upper bound -/

/-- The pairs of `Eo` of a finished class. -/
theorem cnt_finished (hc : 2 ≤ c) (hM : 2 * c ≤ M) (h : BestSys c M m N G χ) {s j : ℕ} (hs : s + 1 ≤ N) (hj : j < m) :
    (Eo (col G χ j) (members c M (col G χ (m + s)))).card ≤ 2 * (c * q c M (col G χ (m + (s + 1)))) := by
  classical
  have hK := @lemmaK V _ _ c (by omega) (H := col G χ j ⊔ col G χ (m + (s + 1)))
    (F := SimpleGraph.mk (fun u v => (col G χ j).Adj u v ∧ ¬ ∃ U ∈ members c M (col G χ (m + s)), u ∈ U ∧ v ∈ U)
      ⟨fun u v h => ⟨h.1.symm, fun ⟨U, h1, h2, h3⟩ => h.2 ⟨U, h1, h3, h2⟩⟩⟩ ⟨fun u h => h.1.ne rfl⟩)
    (X := univ) ((h.1 j hj).mono le_sup_left) (members c M (col G χ (m + (s + 1))))
    (fun D hD => ⟨subset_univ _, hM.trans (mem_members.1 hD).1, (mem_members.1 hD).2.1.mono le_sup_right⟩)
    (fun u v h => Or.inl h.1)
    (fun u _ v _ huv D hD hD' => by
      obtain ⟨U, hU, hDU⟩ := h.member_subset (Nat.lt_succ_self s) hs hD
      exact huv.2 ⟨U, hU, hDU hD'.1, hDU hD'.2⟩)
    (fun u _ v _ huv => h.critical_finished hs hj huv.1 huv.2)
  refine le_trans (card_le_card fun e he => ?_) hK
  simp only [mem_filter, mem_product, mem_univ, true_and]
  exact cnt_mem_Eo.1 he

/-- The sum of the numbers of pieces inside the members of `R_a`. -/
theorem cnt_pieces (hc : 1 ≤ c) (hM : 2 * c ≤ M) {R R' : SimpleGraph V}
    (hsub : ∀ D ∈ members c M R', ∃ U ∈ members c M R, D ⊆ U) :
    ∑ U ∈ members c M R, (((members c M R').filter fun D => D ⊆ U).card + (loose ((members c M R').filter fun D => D ⊆ U) U).card) ≤
      q c M R' + (c - 1) * q c M R := by
  classical
  rw [sum_add_distrib]
  have h1 : ∑ U ∈ members c M R, ((members c M R').filter fun D => D ⊆ U).card ≤ (members c M R').card := by
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.2 fun U _ => filter_subset _ _)
    · intro U hU U' hU' hne
      refine disjoint_left.2 fun D hD hD' => ?_
      obtain ⟨hDm, hDU⟩ := mem_filter.1 hD
      have h2 := card_le_card (subset_inter hDU (mem_filter.1 hD').2)
      have h3 := members_inter hU hU' hne
      have h4 := (mem_members.1 hDm).1
      omega
  have h2 : ∑ U ∈ members c M R, (loose ((members c M R').filter fun D => D ⊆ U) U).card ≤
      (loose (members c M R') univ).card + (c - 1) * (members c M R).card := by
    refine le_trans ?_ (Nat.add_le_add_left (cnt_share (M := M) (R := R) hc) _)
    unfold loose
    rw [cnt_sum_swap (members c M R) (fun x U => ∀ D ∈ (members c M R').filter (fun D => D ⊆ U), x ∉ D), card_filter,
      ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : ∀ U ∈ members c M R', x ∉ U
    · rw [ite_eq_left hx]
      have := card_le_card (s := (members c M R).filter fun U => x ∈ U ∧ ∀ D ∈ (members c M R').filter (fun D => D ⊆ U), x ∉ D)
        (t := (members c M R).filter fun U => x ∈ U) (fun U hU => mem_filter.2 ⟨(mem_filter.1 hU).1, (mem_filter.1 hU).2.1⟩)
      omega
    · rw [ite_eq_right hx, zero_add]
      push Not at hx
      obtain ⟨D, hD, hxD⟩ := hx
      obtain ⟨U0, hU0, hDU⟩ := hsub D hD
      have h0 : U0 ∈ (members c M R).filter fun U => x ∈ U := mem_filter.2 ⟨hU0, hDU hxD⟩
      rw [← card_erase_of_mem h0]
      refine card_le_card fun U hU => ?_
      obtain ⟨hUm, hxU, hUD⟩ := mem_filter.1 hU
      refine mem_erase.2 ⟨?_, mem_filter.2 ⟨hUm, hxU⟩⟩
      rintro rfl
      exact hUD D (mem_filter.2 ⟨hD, hDU⟩) hxD
  have h3 : (c - 1) * (members c M R).card ≤ (c - 1) * q c M R := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have h4 : q c M R' = (members c M R').card + (loose (members c M R') univ).card := rfl
  omega

/-- The pairs of `Eo` of an earlier reserve class. -/
theorem cnt_reserve (hc : 2 ≤ c) (hM : 2 * c ≤ M) (h : BestSys c M m N G χ) {s a : ℕ} (hs : s + 1 ≤ N) (has : a < s) :
    (Eo (col G χ (m + a)) (members c M (col G χ (m + s)))).card ≤
      2 * (c * q c M (col G χ (m + (s + 1)))) + 2 * ((c - 1) * (M + c) * q c M (col G χ (m + a))) := by
  classical
  set Ra := col G χ (m + a) with hRa
  set Fs := members c M (col G χ (m + s)) with hFs
  set F' := members c M (col G χ (m + (s + 1))) with hF'
  set K : Finset V → SimpleGraph V := fun U =>
    SimpleGraph.mk (fun u v => (Ra.Adj u v ∧ ¬ ∃ U ∈ Fs, u ∈ U ∧ v ∈ U) ∧
        ¬ CC c ((Ra ⊔ col G χ (m + (s + 1))).deleteEdges {s(u, v)}) U)
      ⟨fun u v h => ⟨⟨h.1.1.symm, fun ⟨U, h1, h2, h3⟩ => h.1.2 ⟨U, h1, h3, h2⟩⟩, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      ⟨fun u h => h.1.1.ne rfl⟩ with hKdef
  have hK : ∀ U ∈ members c M Ra, ((U ×ˢ U).filter fun e => (K U).Adj e.1 e.2).card ≤
      2 * (c * ((F'.filter fun D => D ⊆ U).card + (loose (F'.filter fun D => D ⊆ U) U).card)) := by
    intro U hU
    have hL := lemmaK (c := c) (by omega) (H := Ra ⊔ col G χ (m + (s + 1))) (F := K U) (X := U)
      ((mem_members.1 hU).2.1.mono le_sup_left) (F'.filter fun D => D ⊆ U)
      (fun D hD => ⟨(mem_filter.1 hD).2, hM.trans (mem_members.1 (mem_filter.1 hD).1).1,
        (mem_members.1 (mem_filter.1 hD).1).2.1.mono le_sup_right⟩)
      (fun u v h => Or.inl h.1.1)
      (fun u _ v _ huv D hD hD' => by
        obtain ⟨U, hU, hDU⟩ := h.member_subset (Nat.lt_succ_self s) hs (mem_filter.1 hD).1
        exact huv.1.2 ⟨U, hU, hDU hD'.1, hDU hD'.2⟩)
      (fun u _ v _ huv => huv.2)
    convert hL
  have hsub : Eo Ra Fs ⊆ Eo Ra (members c M Ra) ∪
      (members c M Ra).biUnion fun U => (U ×ˢ U).filter fun e => (K U).Adj e.1 e.2 := by
    intro e he
    have he' := cnt_mem_Eo.1 he
    by_cases hin : ∃ U ∈ members c M Ra, e.1 ∈ U ∧ e.2 ∈ U
    · obtain ⟨U, hU, h1, h2, h3⟩ := h.critical_reserve has hs he'.1 he'.2 hin
      exact mem_union_right _ (mem_biUnion.2 ⟨U, hU, mem_filter.2 ⟨mem_product.2 ⟨h1, h2⟩, he', h3⟩⟩)
    · exact mem_union_left _ (cnt_mem_Eo.2 ⟨he'.1, hin⟩)
  have h1 := ((card_le_card hsub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum hK)) _)
  have h2 : (Eo Ra (members c M Ra)).card ≤ 2 * ((c - 1) * M * q c M Ra) := outside_le hc hM Ra
  have h3 := cnt_pieces (R := Ra) (R' := col G χ (m + (s + 1))) (by omega : 1 ≤ c) hM
    (fun D hD => h.member_subset (by omega) hs hD)
  rw [← mul_sum, ← mul_sum] at h1
  rw [← hF'] at h3
  have h4 := Nat.mul_le_mul_left c h3
  have h5 : (c - 1) * (M + c) * q c M Ra = (c - 1) * M * q c M Ra + c * ((c - 1) * q c M Ra) := by ring
  rw [h5]
  rw [mul_add] at h4
  omega

/-- Upper bound (ordered pairs). -/
theorem BestSys.upper (hc : 2 ≤ c) (hM : 2 * c ≤ M) (h : BestSys c M m N G χ) {s : ℕ} (hs : s + 1 ≤ N) :
    (Eo G (members c M (col G χ (m + s)))).card ≤
      2 * (c * (m + s) * q c M (col G χ (m + (s + 1)))) +
        2 * ((c - 1) * (M + c) * ∑ a ∈ range (s + 1), q c M (col G χ (m + a))) := by
  classical
  set Fs := members c M (col G χ (m + s)) with hFs
  set Q := q c M (col G χ (m + (s + 1))) with hQ
  have hsub : Eo G Fs ⊆ ((range m).biUnion fun j => Eo (col G χ j) Fs) ∪
      ((range s).biUnion fun a => Eo (col G χ (m + a)) Fs) ∪ Eo (col G χ (m + s)) Fs := by
    intro e he
    obtain ⟨h1, h2⟩ := cnt_mem_Eo.1 he
    have hadj : (col G χ (χ s(e.1, e.2) : ℕ)).Adj e.1 e.2 := ⟨h1, rfl⟩
    have hlt := (χ s(e.1, e.2)).2
    generalize ((χ s(e.1, e.2) : Fin (m + N + 1)) : ℕ) = i at hadj hlt
    rcases Nat.lt_or_ge i m with him | him
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨i, mem_range.2 him, cnt_mem_Eo.2 ⟨hadj, h2⟩⟩))
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le him
      rcases Nat.lt_trichotomy a s with ha | rfl | ha
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨a, mem_range.2 ha, cnt_mem_Eo.2 ⟨hadj, h2⟩⟩))
      · exact mem_union_right _ (cnt_mem_Eo.2 ⟨hadj, h2⟩)
      · exact absurd (h.edge_mem ha (by omega) hadj) h2
  have h0 := ((card_le_card hsub).trans (card_union_le _ _)).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have h1 : ((range m).biUnion fun j => Eo (col G χ j) Fs).card ≤ m * (2 * (c * Q)) := by
    refine card_biUnion_le.trans ?_
    have := sum_le_card_nsmul (range m) (fun j => (Eo (col G χ j) Fs).card) (2 * (c * Q))
      fun j hj => cnt_finished hc hM h hs (mem_range.1 hj)
    rwa [card_range, smul_eq_mul] at this
  have h2 : ((range s).biUnion fun a => Eo (col G χ (m + a)) Fs).card ≤
      s * (2 * (c * Q)) + 2 * ((c - 1) * (M + c) * ∑ a ∈ range s, q c M (col G χ (m + a))) := by
    refine card_biUnion_le.trans ((sum_le_sum fun a ha => cnt_reserve hc hM h hs (mem_range.1 ha)).trans ?_)
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_sum, mul_sum]
  have h3 : (Eo (col G χ (m + s)) Fs).card ≤ 2 * ((c - 1) * (M + c) * q c M (col G χ (m + s))) :=
    (outside_le hc hM _).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))))
  rw [sum_range_succ]
  calc _ ≤ _ := h0
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = _ := by ring

end HighConn
