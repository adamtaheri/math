import AllN.Num

/-! # The lower bound from the connectivity of `G` -/

open Finset Packing HighConn

namespace AllN

variable {V : Type*} [Fintype V] [DecidableEq V] {c P l : ℕ} {χ : Sym2 V → Fin l}

open Tr

theorem low_SP_bb {p : ℕ} {R D : Tr V} {w : V} (h : SP p R w D) : 1 ≤ bb w R := by
  obtain ⟨n, S, T, t, r, hs, hw, -⟩ := h
  generalize hA : two n S T t r = A at hs
  induction hs with
  | refl => subst hA; simp only [bb]; rw [ite_eq_left hw]; omega
  | one n S T _ ih => exact ih
  | left n S T r _ ih => have := ih; simp only [bb]; omega
  | right n S T t _ ih => have := ih; simp only [bb]; omega

theorem low_SP_sub {p : ℕ} {R D : Tr V} {w : V} (h : SP p R w D) : Sub D R := by
  obtain ⟨n, S, T, t, r, hs, hw, hD⟩ := h
  refine num_sub_trans ?_ hs
  rcases hD with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Sub.left _ _ _ _ (Sub.refl _)
  · exact Sub.right _ _ _ _ (Sub.refl _)

theorem low_SP_X {p : ℕ} {R D : Tr V} {w : V} (hR : Ok c P χ R) (h : SP p R w D) : w ∈ R.nd.X := by
  by_contra hw
  have := (num_out hR hw).2.1
  have := low_SP_bb h
  omega

theorem low_lv_mono {A t : Tr V} (h : Sub A t) (v : V) : lv v A ≤ lv v t := by
  induction h with
  | refl => exact le_rfl
  | one n S T _ ih => exact ih
  | left n S T r _ ih => simp only [lv]; omega
  | right n S T t _ ih => simp only [lv]; omega

/-- outside a leaf there is a vertex with no small pair above that leaf -/
theorem low_exists_out (hP : c ≤ P) (p : ℕ) {R : Tr V} (hR : Ok c P χ R) (hn : ∀ n, R ≠ leaf n) {L : Finset V} (hL : L ∈ lf R) :
    ∃ y, y ∉ L ∧ ¬ ∃ D, SP p R y D ∧ L ∈ lf D := by
  cases R with
  | leaf n => exact absurd rfl (hn n)
  | dead n => exact absurd hL (notMem_empty L)
  | one n S T t =>
    obtain ⟨hs, -, hX, -⟩ := hR.loc.shape
    obtain ⟨y, hy⟩ := hs.ne2
    rw [mem_sdiff] at hy
    refine ⟨y, fun h => hy.2 (hX ▸ (num_lf hR.kid1 L hL).1 h), ?_⟩
    rintro ⟨D, ⟨n', S', T', t', r', h1, h2⟩, -⟩
    cases h1 with
    | one _ _ _ h1 => exact hy.2 (hX ▸ low_SP_X hR.kid1 ⟨n', S', T', t', r', h1, h2⟩)
  | two n S T t r =>
    obtain ⟨hs, -, hX, -, hX', -⟩ := hR.loc.shape
    have hno : ∀ L, L ∈ lf t → L ∈ lf r → False := fun L h1 h2 => by
      have a := num_lf hR.kidl L h1
      have b := num_lf hR.kidr L h2
      have := card_le_card (subset_inter (hX ▸ a.1) (hX' ▸ b.1))
      have := hs.cap
      omega
    rcases mem_union.1 hL with hL | hL
    · obtain ⟨y, hy⟩ := hs.ne2
      rw [mem_sdiff] at hy
      refine ⟨y, fun h => hy.2 (hX ▸ (num_lf hR.kidl L hL).1 h), ?_⟩
      rintro ⟨D, ⟨n', S', T', t', r', h1, h2, h3⟩, h4⟩
      cases h1 with
      | refl => exact hy.2 (mem_inter.1 h2).1
      | left _ _ _ _ h1 => exact hy.2 (hX ▸ low_SP_X hR.kidl ⟨n', S', T', t', r', h1, h2, h3⟩)
      | right _ _ _ _ h1 =>
        exact hno L hL (num_lf_mono (low_SP_sub ⟨n', S', T', t', r', h1, h2, h3⟩) h4)
    · obtain ⟨y, hy⟩ := hs.ne1
      rw [mem_sdiff] at hy
      refine ⟨y, fun h => hy.2 (hX' ▸ (num_lf hR.kidr L hL).1 h), ?_⟩
      rintro ⟨D, ⟨n', S', T', t', r', h1, h2, h3⟩, h4⟩
      cases h1 with
      | refl => exact hy.2 (mem_inter.1 h2).2
      | right _ _ _ _ h1 => exact hy.2 (hX' ▸ low_SP_X hR.kidr ⟨n', S', T', t', r', h1, h2, h3⟩)
      | left _ _ _ _ h1 =>
        exact hno L (num_lf_mono (low_SP_sub ⟨n', S', T', t', r', h1, h2, h3⟩) h4) hL

/-- a node containing an unshared vertex of a leaf lies above that leaf -/
theorem low_path {R D : Tr V} (hR : Ok c P χ R) (hD : Sub D R) {v : V} (hb : bb v R = 0) {L : Finset V} (hL : L ∈ lf R) (hv : v ∈ L)
    (hvD : v ∈ D.nd.X) : L ∈ lf D := by
  induction hD with
  | refl => exact hL
  | one n S T _ ih => exact ih hR.kid1 hb hL
  | left n S T r hs ih =>
    obtain ⟨-, -, hX, -, hX', -⟩ := hR.loc.shape
    simp only [bb] at hb
    refine ih hR.kidl (by omega) ?_
    rcases mem_union.1 hL with h | h
    · exact h
    · exfalso
      rw [ite_eq_left (mem_inter.2 ⟨hX ▸ num_sub_X hR.kidl hs hvD, hX' ▸ (num_lf hR.kidr L h).1 hv⟩)] at hb
      omega
  | right n S T t hs ih =>
    obtain ⟨-, -, hX, -, hX', -⟩ := hR.loc.shape
    simp only [bb] at hb
    refine ih hR.kidr (by omega) ?_
    rcases mem_union.1 hL with h | h
    · exfalso
      rw [ite_eq_left (mem_inter.2 ⟨hX ▸ (num_lf hR.kidl L h).1 hv, hX' ▸ num_sub_X hR.kidr hs hvD⟩)] at hb
      omega
    · exact h

/-- **Lower bound.** -/
theorem lower (hc : 1 ≤ c) (hP : c ≤ P) {k : ℕ} (hPk : P ≤ k) {R : Tr V} (hR : Ok c P χ R) (hX : R.nd.X = univ)
    (hn : ∀ n, R ≠ leaf n) {G : SimpleGraph V} (hG : IsKConnected G k) {J : Finset V} (hJ : ∀ v, v ∈ J ↔ lv v R = 0) (p : ℕ) :
    P * k * (ka R + J.card) ≤ P * (Out G p R J).card + 2 * k * ((c - 1) * nb R) + P * ((c - 1) * p * nb R) := by
  classical
  let g : Tr V → Finset (V ⊕ Finset V) := fun D => (J ∩ D.nd.X).disjSum (lf D)
  let Y : V ⊕ Finset V → Finset V := fun a => univ.filter fun w => ∃ D, SP p R w D ∧ a ∈ g D
  have hg : ∀ D, Sub D R → (g D).card ≤ rh D := by
    intro D hD
    simp only [g]
    rw [card_disjSum, num_lf_card hP (hR.sub hD), rh, add_comm]
    refine Nat.add_le_add_left ?_ _
    rw [← num_ite_sum]
    refine sum_le_sum fun v _ => ?_
    split_ifs with hv
    · rw [mem_inter] at hv
      have h1 := num_in (hR.sub hD) hv.2
      have h2 := low_lv_mono hD v
      have h3 := (hJ v).1 hv.1
      omega
    · omega
  -- the pairs
  have hZ : ∑ a ∈ J.disjSum (lf R), (Y a).card ≤ (c - 1) * p * nb R := by
    have h1 : (((J.disjSum (lf R)) ×ˢ (univ : Finset V)).filter fun e => e.2 ∈ Y e.1).card = ∑ a ∈ J.disjSum (lf R), (Y a).card := by
      rw [card_filter, sum_product]
      refine sum_congr rfl fun a _ => ?_
      rw [← card_filter]
      congr 1
      ext w
      simp only [mem_filter, mem_univ, true_and]
    rw [← h1]
    refine num_SP hc p g hR hg _ fun e he => ?_
    exact (mem_filter.1 (mem_filter.1 he).2).2
  rw [sum_disjSum] at hZ
  set O := Out G p R J with hO
  have hOmem : ∀ v w, (v, w) ∈ O ↔ G.Adj v w ∧ ¬ Ex p R J v w ∧ ∀ L ∈ lf R, ¬ (v ∈ L ∧ w ∈ L) := by
    intro v w
    rw [hO, Out, mem_filter]
    simp
  have hJ' : ∀ v, v ∉ J ↔ ∃ L ∈ lf R, v ∈ L := by
    intro v
    rw [← num_lv_pos, hJ]; omega
  -- vertices in no leaf
  have h1 : ∀ x ∈ J, k ≤ (O.filter fun e => e.1 = x).card + (Y (Sum.inl x)).card := by
    intro x hx
    refine (hG.le_degree x).trans ?_
    have h2 : (univ.filter fun w => G.Adj x w) ⊆ (univ.filter fun w => (x, w) ∈ O) ∪ Y (Sum.inl x) := by
      intro w hw
      have hw := (mem_filter.1 hw).2
      rw [mem_union, mem_filter, hOmem]
      by_cases h : Ex p R J x w
      · right
        rcases h with ⟨h, -⟩ | ⟨-, D, hD, hxD⟩
        · exact absurd hx h
        · exact mem_filter.2 ⟨mem_univ _, D, hD, inl_mem_disjSum.2 (mem_inter.2 ⟨hx, hxD⟩)⟩
      · left
        exact ⟨mem_univ _, hw, h, fun L hL hxL => (hJ' x).2 ⟨L, hL, hxL.1⟩ hx⟩
    refine (card_le_card h2).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
    rw [← card_image_of_injective _ (Prod.mk_right_injective x)]
    refine card_le_card fun e he => ?_
    obtain ⟨w, hw, rfl⟩ := mem_image.1 he
    exact mem_filter.2 ⟨(mem_filter.1 hw).2, rfl⟩
  -- leaves
  have h2 : ∀ L ∈ lf R, P * k ≤ P * (O.filter fun e => e.1 ∈ L ∧ bb e.1 R = 0).card + k * (L.filter fun v => 1 ≤ bb v R).card +
      P * (Y (Sum.inr L)).card := by
    intro L hL
    obtain ⟨-, hLP⟩ := num_lf hR L hL
    set Lf := L.filter fun v => bb v R = 0 with hLf
    set Ls := L.filter fun v => 1 ≤ bb v R with hLs
    set X := Y (Sum.inr L) with hXdef
    have hXm : ∀ w, w ∈ X ↔ ∃ D, SP p R w D ∧ L ∈ lf D := by
      intro w
      simp only [hXdef, Y, g, mem_filter, mem_univ, true_and, inr_mem_disjSum]
    rcases Lf.eq_empty_or_nonempty with he | hne
    · have : Ls = L := filter_true_of_mem fun v hv => by
        by_contra h
        exact notMem_empty v (he ▸ mem_filter.2 ⟨hv, by omega⟩)
      rw [this, mul_comm P k]
      have := Nat.mul_le_mul_left k hLP.le
      omega
    · set B := (univ : Finset V) \ (L ∪ X) with hB
      have hBne : B.Nonempty := by
        obtain ⟨y, hy1, hy2⟩ := low_exists_out hP p hR hn hL
        exact ⟨y, mem_sdiff.2 ⟨mem_univ _, fun h => (mem_union.1 h).elim hy1 fun h => hy2 ((hXm y).1 h)⟩⟩
      have hXbb : ∀ w ∈ X, 1 ≤ bb w R := fun w hw => by
        obtain ⟨D, hD, -⟩ := (hXm w).1 hw
        exact low_SP_bb hD
      have hcut := hG.cut (S := Lf) (T := B) (W := Ls ∪ X) hne hBne
        (disjoint_left.2 fun v h h' => (mem_sdiff.1 h').2 (mem_union_left _ (mem_filter.1 h).1))
        (disjoint_left.2 fun v h h' => by
          have h3 := (mem_filter.1 h).2
          rcases mem_union.1 h' with h' | h'
          · have := (mem_filter.1 h').2; omega
          · have := hXbb v h'; omega)
        (disjoint_left.2 fun v h h' => (mem_sdiff.1 h).2 (by
          rcases mem_union.1 h' with h' | h'
          · exact mem_union_left _ (mem_filter.1 h').1
          · exact mem_union_right _ h'))
        (by
          ext v
          simp only [mem_union, mem_univ, iff_true, hB, mem_sdiff, true_and, hLf, hLs, mem_filter]
          by_cases h3 : v ∈ L <;> by_cases h4 : v ∈ X <;> by_cases h5 : bb v R = 0 <;> simp [h3, h4, h5] <;> omega)
      have hsub : ((Lf ×ˢ B).filter fun e => G.Adj e.1 e.2) ⊆ O.filter fun e => e.1 ∈ L ∧ bb e.1 R = 0 := by
        rintro ⟨v, w⟩ he
        obtain ⟨h3, h4⟩ := mem_filter.1 he
        obtain ⟨h5, h6⟩ := mem_product.1 h3
        obtain ⟨h7, h8⟩ := mem_filter.1 h5
        rw [hB, mem_sdiff, mem_union, not_or] at h6
        refine mem_filter.2 ⟨(hOmem v w).2 ⟨h4, ?_, ?_⟩, h7, h8⟩
        · rintro (⟨-, h9⟩ | ⟨-, D, hD, hvD⟩)
          · simp only at h8 h9; omega
          · exact h6.2.2 ((hXm w).2 ⟨D, hD, low_path hR (low_SP_sub hD) h8 hL h7 hvD⟩)
        · rintro L' hL' ⟨h9, h10⟩
          have : L' ∈ lf R := hL'
          have h11 : lv v R ≤ 1 := by
            have := num_in hR (v := v) (by rw [hX]; exact mem_univ _)
            simp only at h8
            omega
          have h12 := card_le_one.1 ((num_lf_lv R v).trans h11) L (mem_filter.2 ⟨hL, h7⟩) L' (mem_filter.2 ⟨hL', h9⟩)
          exact h6.2.1 (h12 ▸ h10)
      have h3 := card_le_card hsub
      have h4 := card_union_le Ls X
      have h5 : k ≤ (O.filter fun e => e.1 ∈ L ∧ bb e.1 R = 0).card + Ls.card + X.card := by omega
      have h6 := Nat.mul_le_mul_left P h5
      have h7 := Nat.mul_le_mul_right Ls.card hPk
      rw [mul_add, mul_add] at h6
      omega
  -- sums
  have h3 : ∑ x ∈ J, (O.filter fun e => e.1 = x).card + ∑ L ∈ lf R, (O.filter fun e => e.1 ∈ L ∧ bb e.1 R = 0).card ≤ O.card := by
    rw [← card_biUnion, ← card_biUnion, ← card_union_of_disjoint]
    · refine card_le_card fun e he => ?_
      rcases mem_union.1 he with he | he
      · obtain ⟨x, -, hx⟩ := mem_biUnion.1 he; exact (mem_filter.1 hx).1
      · obtain ⟨x, -, hx⟩ := mem_biUnion.1 he; exact (mem_filter.1 hx).1
    · refine disjoint_left.2 fun e he he' => ?_
      obtain ⟨x, hx, hx'⟩ := mem_biUnion.1 he
      obtain ⟨L, hL, hL'⟩ := mem_biUnion.1 he'
      have h4 := (mem_filter.1 hx').2
      exact (hJ' x).2 ⟨L, hL, h4 ▸ (mem_filter.1 hL').2.1⟩ hx
    · intro L hL L' hL' hne
      refine disjoint_left.2 fun e he he' => hne ?_
      obtain ⟨-, h4, h5⟩ := mem_filter.1 he
      obtain ⟨-, h6, -⟩ := mem_filter.1 he'
      have h11 : lv e.1 R ≤ 1 := by
        have := num_in hR (v := e.1) (by rw [hX]; exact mem_univ _)
        omega
      exact card_le_one.1 ((num_lf_lv R e.1).trans h11) L (mem_filter.2 ⟨hL, h4⟩) L' (mem_filter.2 ⟨hL', h6⟩)
    · intro x hx y hy hne
      refine disjoint_left.2 fun e he he' => hne ?_
      rw [← (mem_filter.1 he).2, (mem_filter.1 he').2]
  have h4 : ∑ L ∈ lf R, (L.filter fun v => 1 ≤ bb v R).card ≤ 2 * ((c - 1) * nb R) := by
    refine le_trans ?_ (Nat.mul_le_mul_left 2 (num_bb hc hR))
    have : ∀ L : Finset V, (L.filter fun v => 1 ≤ bb v R).card = ∑ v, if v ∈ L ∧ 1 ≤ bb v R then 1 else 0 := by
      intro L
      rw [← card_filter]
      congr 1
      ext v; simp
    simp only [this]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun v _ => ?_
    by_cases hb : 1 ≤ bb v R
    · simp only [hb, and_true]
      rw [← card_filter]
      have := num_lf_lv R v
      have := num_in hR (v := v) (by rw [hX]; exact mem_univ _)
      omega
    · simp [hb]
  have h5 := sum_le_sum h1
  have h6 := sum_le_sum h2
  rw [sum_const, smul_eq_mul, sum_add_distrib] at h5
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, num_lf_card hP hR] at h6
  have h7 := Nat.mul_le_mul_left P h5
  have h8 := Nat.mul_le_mul_left P h3
  have h9 := Nat.mul_le_mul_left P hZ
  have h10 := Nat.mul_le_mul_left k h4
  have e1 : P * k * (ka R + J.card) = ka R * (P * k) + P * (J.card * k) := by ring
  have e2 : 2 * k * ((c - 1) * nb R) = k * (2 * ((c - 1) * nb R)) := by ring
  rw [e1, e2]
  rw [mul_add] at h7 h8 h9
  omega

end AllN
