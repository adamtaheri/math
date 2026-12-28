import AllN.OwnB
import AllN.Low

/-! # Excluded pairs and the upper bound -/

open Finset Packing HighConn

namespace AllN

variable {V : Type*} [Fintype V] [DecidableEq V] {c P l : ℕ} {χ : Sym2 V → Fin l} {j : ℕ}

open Tr

/-- number of all lost pairs of class `j` -/
noncomputable def ll (χ : Sym2 V → Fin l) (j : ℕ) : Tr V → ℕ
  | leaf _ => 0
  | dead n => (l0 χ j (dead n)).card
  | one n S T t => (l0 χ j (one n S T t)).card + ll χ j t
  | two n S T t r => (l0 χ j (two n S T t r)).card + (ll χ j t + ll χ j r)

theorem own_ll (t : Tr V) : osum j (fun A => (lo χ j A).card) t + (zl χ j t).card ≤ ll χ j t := by
  induction t with
  | leaf n => simp only [osum, zl, lo]; split_ifs <;> simp
  | dead n =>
    by_cases hg : gd j (dead n)
    · simp only [osum, zl, ll, ite_eq_left hg, lo, card_empty]; omega
    · simp only [osum, zl, ll, ite_eq_right hg, lo]; omega
  | one n S T t ih =>
    have h1 := card_union_le (l0 χ j (one n S T t)) (zl χ j t)
    rw [← own_lo_one] at h1
    by_cases hg : gd j (one n S T t)
    · have e : zl χ j (one n S T t) = ∅ := ite_eq_left hg
      simp only [osum, e, ll, ite_eq_left hg, card_empty]; omega
    · have e : zl χ j (one n S T t) = lo χ j (one n S T t) := ite_eq_right hg
      simp only [osum, e, ll, ite_eq_right hg]; omega
  | two n S T t r iht ihr =>
    have h1 := card_union_le (l0 χ j (two n S T t r)) (zl χ j t ∪ zl χ j r)
    have h2 := card_union_le (zl χ j t) (zl χ j r)
    rw [← own_lo_two] at h1
    by_cases hg : gd j (two n S T t r)
    · have e : zl χ j (two n S T t r) = ∅ := ite_eq_left hg
      simp only [osum, e, ll, ite_eq_left hg, card_empty]; omega
    · have e : zl χ j (two n S T t r) = lo χ j (two n S T t r) := ite_eq_right hg
      simp only [osum, e, ll, ite_eq_right hg]; omega

/-- pairs of `Z` in the zones, each counted once -/
theorem own_pack (Z : Finset (V × V)) {t : Tr V} (h : Ok c P χ t) :
    osum j (fun A => (Z ∩ (cr χ j A ∪ lo χ j A)).card) t + (Z ∩ (zc χ j t ∪ zl χ j t)).card ≤ (Z ∩ cp χ t.nd.F j).card := by
  induction t with
  | leaf n =>
    simp only [osum, zc, zl, cr, lo]; split_ifs <;> simp
  | dead n =>
    by_cases hg : gd j (dead n)
    · simp only [osum, zc, zl, ite_eq_left hg, cr, lo, empty_union, inter_empty, card_empty]; exact le_rfl
    · simp only [osum, zc, zl, ite_eq_right hg, cr, lo, empty_union]; rw [zero_add]; exact le_rfl
  | one n S T t ih =>
    obtain ⟨hs, -, -, hF⟩ := h.loc.shape
    have h1 := ih h.kid1
    have h2 : (Z ∩ (cr χ j (one n S T t) ∪ lo χ j (one n S T t))).card ≤
        (Z ∩ (xp χ n.F j S T ∪ l0 χ j (one n S T t))).card + (Z ∩ (zc χ j t ∪ zl χ j t)).card := by
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      rw [own_cr_one, own_lo_one]
      intro e he
      simp only [mem_inter, mem_union] at he ⊢
      tauto
    have h3 : (Z ∩ (xp χ n.F j S T ∪ l0 χ j (one n S T t))).card + (Z ∩ cp χ t.nd.F j).card ≤ (Z ∩ cp χ n.F j).card := by
      rw [← card_union_of_disjoint]
      · refine card_le_card fun e he => ?_
        rw [hF] at he
        simp only [mem_inter, mem_union, own_mem_xp, own_sub_cp, l0, mem_filter] at he ⊢
        tauto
      · refine disjoint_left.2 fun e he he' => ?_
        rw [hF] at he'
        simp only [mem_inter, mem_union, own_mem_xp, own_sub_cp, l0, mem_filter, mem_sdiff] at he he'
        tauto
    show _ ≤ (Z ∩ cp χ n.F j).card
    by_cases hg : gd j (one n S T t)
    · have e : zl χ j (one n S T t) = ∅ := ite_eq_left hg
      have e' : zc χ j (one n S T t) = ∅ := ite_eq_left hg
      simp only [osum, e, e', ite_eq_left hg, empty_union, inter_empty, card_empty]; omega
    · have e : zl χ j (one n S T t) = lo χ j (one n S T t) := ite_eq_right hg
      have e' : zc χ j (one n S T t) = cr χ j (one n S T t) := ite_eq_right hg
      simp only [osum, e, e', ite_eq_right hg]; omega
  | two n S T t r iht ihr =>
    obtain ⟨hs, hT, -, hF, -, hF'⟩ := h.loc.shape
    have hS := hs.bigS
    have h1 := iht h.kidl
    have h1' := ihr h.kidr
    have h2 : (Z ∩ (cr χ j (two n S T t r) ∪ lo χ j (two n S T t r))).card ≤
        (Z ∩ (xp χ n.F j S T ∪ l0 χ j (two n S T t r))).card + ((Z ∩ (zc χ j t ∪ zl χ j t)).card +
          (Z ∩ (zc χ j r ∪ zl χ j r)).card) := by
      refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
      rw [own_cr_two, own_lo_two]
      intro e he
      simp only [mem_inter, mem_union] at he ⊢
      obtain ⟨hz, (h | h | h) | (h | h | h)⟩ := he <;> simp [hz, h]
    have h3 : (Z ∩ (xp χ n.F j S T ∪ l0 χ j (two n S T t r))).card + ((Z ∩ cp χ t.nd.F j).card + (Z ∩ cp χ r.nd.F j).card) ≤
        (Z ∩ cp χ n.F j).card := by
      rw [← card_union_of_disjoint, ← card_union_of_disjoint]
      · refine card_le_card fun e he => ?_
        rw [hF, hF'] at he
        simp only [mem_union, mem_inter, own_mem_xp, own_sub_cp, l0, mem_filter] at he ⊢
        obtain ⟨hz, h | h⟩ | ⟨hz, h⟩ | ⟨hz, h⟩ := he
        · exact ⟨hz, h.1⟩
        · exact ⟨hz, h.1⟩
        · exact ⟨hz, h.1⟩
        · exact ⟨hz, h.1⟩
      · refine disjoint_left.2 fun e he he' => ?_
        rw [hF, hF'] at he'
        simp only [mem_union, mem_inter, own_mem_xp, own_sub_cp, l0, mem_filter, mem_sdiff] at he he'
        by_cases a1 : e.1 ∈ S <;> by_cases a2 : e.1 ∈ T <;> by_cases b1 : e.2 ∈ S <;> by_cases b2 : e.2 ∈ T <;>
          simp [a1, a2, b1, b2, hT, hS] at he he'
      · refine disjoint_left.2 fun e he he' => ?_
        rw [hF] at he
        rw [hF'] at he'
        rw [mem_inter, own_sub_cp] at he he'
        tauto
    show _ ≤ (Z ∩ cp χ n.F j).card
    by_cases hg : gd j (two n S T t r)
    · have e : zl χ j (two n S T t r) = ∅ := ite_eq_left hg
      have e' : zc χ j (two n S T t r) = ∅ := ite_eq_left hg
      simp only [osum, e, e', ite_eq_left hg, empty_union, inter_empty, card_empty]; omega
    · have e : zl χ j (two n S T t r) = lo χ j (two n S T t r) := ite_eq_right hg
      have e' : zc χ j (two n S T t r) = cr χ j (two n S T t r) := ite_eq_right hg
      simp only [osum, e, e', ite_eq_right hg]; omega

/-- pairs of `Z` inside no leaf cross somewhere or are lost -/
theorem own_decomp (Z : Finset (V × V)) {t : Tr V} (h : Ok c P χ t) (hZ : ∀ e ∈ Z, ∀ L ∈ lf t, ¬ (e.1 ∈ L ∧ e.2 ∈ L)) :
    (Z ∩ cp χ t.nd.F j).card ≤ osum j (fun A => (Z ∩ cr χ j A).card) t + (Z ∩ zc χ j t).card + ll χ j t := by
  induction t with
  | leaf n =>
    have : Z ∩ cp χ (leaf n).nd.F j = ∅ := eq_empty_of_forall_notMem fun e he => by
      rw [mem_inter] at he
      exact hZ e he.1 n.X (mem_singleton_self _) (h.loc.inX _ _ (own_mem_cp.1 he.2).1)
    rw [this]; simp
  | dead n =>
    simp only [ll, l0]
    exact (card_le_card inter_subset_right).trans (Nat.le_add_left _ _)
  | one n S T t ih =>
    have h1 := ih h.kid1 hZ
    have h2 : (Z ∩ cp χ n.F j).card ≤ (Z ∩ xp χ n.F j S T).card + (l0 χ j (one n S T t)).card + (Z ∩ cp χ t.nd.F j).card := by
      refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      intro e he
      rw [mem_inter] at he
      rw [mem_union, mem_union, mem_inter, mem_inter]
      rcases own_split_one h.loc he.2 with h1 | h1 | h1 <;> simp [he.1, h1]
    have h3 : (Z ∩ cr χ j (one n S T t)).card = (Z ∩ xp χ n.F j S T).card + (Z ∩ zc χ j t).card := by
      rw [own_cr_one, inter_union_distrib_left, card_union_of_disjoint]
      refine disjoint_left.2 fun e he he' => ?_
      obtain ⟨-, -, -, hF⟩ := h.loc.shape
      have h4 := own_cr_cp h.kid1 (own_zc_sub_cr t (mem_inter.1 he').2)
      rw [hF, own_sub_cp] at h4
      have h5 := (own_mem_xp.1 (mem_inter.1 he).2).2
      rw [mem_sdiff, mem_sdiff, mem_sdiff, mem_sdiff] at h5
      tauto
    show (Z ∩ cp χ n.F j).card ≤ _
    by_cases hg : gd j (one n S T t)
    · have e' : zc χ j (one n S T t) = ∅ := ite_eq_left hg
      simp only [osum, e', ite_eq_left hg, inter_empty, card_empty, ll]; omega
    · have e' : zc χ j (one n S T t) = cr χ j (one n S T t) := ite_eq_right hg
      simp only [osum, e', ite_eq_right hg, ll]; omega
  | two n S T t r iht ihr =>
    have h1 := iht h.kidl fun e he L hL => hZ e he L (mem_union_left _ hL)
    have h1' := ihr h.kidr fun e he L hL => hZ e he L (mem_union_right _ hL)
    have h2 : (Z ∩ cp χ n.F j).card ≤ (Z ∩ xp χ n.F j S T).card + (l0 χ j (two n S T t r)).card +
        ((Z ∩ cp χ t.nd.F j).card + (Z ∩ cp χ r.nd.F j).card) := by
      refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
      intro e he
      rw [mem_inter] at he
      rw [mem_union, mem_union, mem_union, mem_inter, mem_inter, mem_inter]
      rcases own_split_two h.loc he.2 with h1 | h1 | h1 | h1 <;> simp [he.1, h1]
    have h3 : (Z ∩ cr χ j (two n S T t r)).card = (Z ∩ xp χ n.F j S T).card + ((Z ∩ zc χ j t).card + (Z ∩ zc χ j r).card) := by
      obtain ⟨hs, hT, -, hF, -, hF'⟩ := h.loc.shape
      have hS := hs.bigS
      rw [own_cr_two, inter_union_distrib_left, inter_union_distrib_left, card_union_of_disjoint, card_union_of_disjoint]
      · refine disjoint_left.2 fun e he he' => ?_
        have h4 := own_cr_cp h.kidl (own_zc_sub_cr t (mem_inter.1 he).2)
        have h4' := own_cr_cp h.kidr (own_zc_sub_cr r (mem_inter.1 he').2)
        rw [hF, own_sub_cp] at h4
        rw [hF', own_sub_cp] at h4'
        tauto
      · refine disjoint_left.2 fun e he he' => ?_
        have h5 := (own_mem_xp.1 (mem_inter.1 he).2).2
        rw [mem_sdiff, mem_sdiff, mem_sdiff, mem_sdiff] at h5
        rcases mem_union.1 he' with he' | he'
        · have h4 := own_cr_cp h.kidl (own_zc_sub_cr t (mem_inter.1 he').2)
          rw [hF, own_sub_cp] at h4
          tauto
        · have h4 := own_cr_cp h.kidr (own_zc_sub_cr r (mem_inter.1 he').2)
          rw [hF', own_sub_cp] at h4
          tauto
    show (Z ∩ cp χ n.F j).card ≤ _
    by_cases hg : gd j (two n S T t r)
    · have e' : zc χ j (two n S T t r) = ∅ := ite_eq_left hg
      simp only [osum, e', ite_eq_left hg, inter_empty, card_empty, ll]; omega
    · have e' : zc χ j (two n S T t r) = cr χ j (two n S T t r) := ite_eq_right hg
      simp only [osum, e', ite_eq_right hg, ll]; omega

/-! ### lost pairs of all classes together -/

theorem own_sum_filter (F : SimpleGraph V) (Q : V × V → Prop) [DecidablePred Q] :
    ∑ j ∈ range l, ((cp χ F j).filter Q).card ≤ (univ.filter Q).card := by
  rw [← card_biUnion]
  · refine card_le_card fun e he => ?_
    obtain ⟨j, -, h⟩ := mem_biUnion.1 he
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩
  · intro i _ j _ hij
    refine disjoint_left.2 fun e h1 h2 => hij ?_
    rw [← (own_mem_cp.1 (mem_filter.1 h1).1).2, (own_mem_cp.1 (mem_filter.1 h2).1).2]

theorem own_ll_sum (hc : 1 ≤ c) {t : Tr V} (h : Ok c P χ t) : ∑ j ∈ range l, ll χ j t ≤ 2 * P * dl t + c * c * nb t := by
  induction t with
  | leaf n => simp [ll]
  | dead n =>
    have h1 : n.X.card ≤ 2 * P := h.loc.shape
    have h2 := own_sum_filter (χ := χ) n.F fun e => e.1 ∈ n.X ∧ e.2 ∈ n.X
    have h3 : (univ.filter fun e : V × V => e.1 ∈ n.X ∧ e.2 ∈ n.X) = n.X ×ˢ n.X := by ext e; simp
    rw [h3, card_product] at h2
    rw [num_dl_dead]
    have h4 : ∀ j, ll χ j (dead n) = ((cp χ n.F j).filter fun e => e.1 ∈ n.X ∧ e.2 ∈ n.X).card := fun j => by
      simp only [ll, l0]
      congr 1
      exact (filter_true_of_mem fun e he => h.loc.inX e.1 e.2 (own_mem_cp.1 he).1).symm
    simp only [h4]
    have := Nat.mul_le_mul_right n.X.card h1
    omega
  | one n S T t ih =>
    obtain ⟨hs, hT, -, hF⟩ := h.loc.shape
    have h1 := ih h.kid1
    have h2 := own_sum_filter (χ := χ) n.F fun e => (e.1 ∈ T ∧ e.2 ∈ T) ∧ ¬ (e.1 ∈ S ∧ e.2 ∈ S)
    have h3 : (univ.filter fun e : V × V => (e.1 ∈ T ∧ e.2 ∈ T) ∧ ¬ (e.1 ∈ S ∧ e.2 ∈ S)).card ≤ 2 * P * (T \ S).card := by
      have : (univ.filter fun e : V × V => (e.1 ∈ T ∧ e.2 ∈ T) ∧ ¬ (e.1 ∈ S ∧ e.2 ∈ S)) ⊆ (T \ S) ×ˢ T ∪ T ×ˢ (T \ S) := by
        intro e he
        simp only [mem_filter, mem_union, mem_product, mem_sdiff] at he ⊢
        tauto
      refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
      rw [card_product, card_product]
      have := Nat.mul_le_mul_right (T \ S).card hT
      rw [mul_comm (T \ S).card, mul_assoc]
      omega
    simp only [ll, sum_add_distrib]
    rw [num_dl_one, mul_add]
    have h4 : ∀ j, (l0 χ j (one n S T t)).card = ((cp χ n.F j).filter fun e => (e.1 ∈ T ∧ e.2 ∈ T) ∧ ¬ (e.1 ∈ S ∧ e.2 ∈ S)).card :=
      fun j => rfl
    simp only [h4, nb]
    omega
  | two n S T t r iht ihr =>
    obtain ⟨hs, hT, -, hF, -, hF'⟩ := h.loc.shape
    have h1 := iht h.kidl
    have h1' := ihr h.kidr
    have h2 := own_sum_filter (χ := χ) n.F fun e => (e.1 ∈ T ∧ e.2 ∈ T) ∧ (e.1 ∈ S ∧ e.2 ∈ S)
    have h3 : (univ.filter fun e : V × V => (e.1 ∈ T ∧ e.2 ∈ T) ∧ (e.1 ∈ S ∧ e.2 ∈ S)).card ≤ c * c := by
      have : (univ.filter fun e : V × V => (e.1 ∈ T ∧ e.2 ∈ T) ∧ (e.1 ∈ S ∧ e.2 ∈ S)) ⊆ (S ∩ T) ×ˢ (S ∩ T) := by
        intro e he
        simp only [mem_filter, mem_product, mem_inter] at he ⊢
        tauto
      refine (card_le_card this).trans ?_
      rw [card_product]
      exact Nat.mul_le_mul hs.cap.le hs.cap.le
    simp only [ll, sum_add_distrib]
    rw [num_dl_two, mul_add]
    have h4 : ∀ j, (l0 χ j (two n S T t r)).card = ((cp χ n.F j).filter fun e => (e.1 ∈ T ∧ e.2 ∈ T) ∧ (e.1 ∈ S ∧ e.2 ∈ S)).card :=
      fun j => rfl
    simp only [h4, nb]
    have e : c * c * (nb t + nb r + 1) = c * c * nb t + c * c * nb r + c * c := by ring
    omega

/-! ### tokens and excluded pairs -/

theorem own_deg {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V} (h : CC c H X) {u : V} (hu : u ∈ X) :
    c ≤ (X.filter fun v => H.Adj u v).card := by
  have h0 := h.1
  set N := X.filter fun v => H.Adj u v with hN
  have huN : u ∉ N := fun h => H.loopless.irrefl u (mem_filter.1 h).2
  rcases ((X \ N).erase u).eq_empty_or_nonempty with he | hne
  · have h1 : X ⊆ insert u N := by
      intro x hx
      by_contra hc
      rw [mem_insert, not_or] at hc
      exact notMem_empty x (he ▸ mem_erase.2 ⟨hc.1, mem_sdiff.2 ⟨hx, hc.2⟩⟩)
    have := (card_le_card h1).trans (card_insert_le _ _)
    omega
  · have := h.2 {u} ((X \ N).erase u) (singleton_nonempty u) hne (disjoint_singleton_left.2 (notMem_erase _ _))
      (union_subset (singleton_subset_iff.2 hu) ((erase_subset _ _).trans sdiff_subset)) (by
        intro a ha b hb hab
        rw [mem_singleton.1 ha] at hab
        rw [mem_erase, mem_sdiff] at hb
        exact hb.2.2 (mem_filter.2 ⟨hb.2.1, hab⟩))
    refine this.trans (card_le_card fun x hx => ?_)
    simp only [mem_sdiff, mem_union, mem_singleton, mem_erase, not_or, not_and, not_not] at hx
    exact hx.2.2 hx.2.1 hx.1

theorem own_de_mono {A t : Tr V} (h : Sub A t) (v : V) : de v A ≤ de v t := by
  induction h with
  | refl => exact le_rfl
  | one n S T _ ih => simp only [de]; omega
  | left n S T r _ ih => simp only [de]; omega
  | right n S T t _ ih => simp only [de]; omega

theorem own_lf_fr (hj : j < l) {t : Tr V} (h : Ok c P χ t) : ∀ L ∈ lf t, ∃ D ∈ fr j t, L ⊆ D := by
  induction t with
  | leaf n => intro L hL; exact ⟨n.X, mem_singleton_self _, (mem_singleton.1 hL).le⟩
  | dead n => intro L hL; exact absurd hL (notMem_empty _)
  | one n S T t ih =>
    intro L hL
    by_cases hg : gd j (one n S T t)
    · refine ⟨n.X, ?_, (num_lf h L hL).1⟩
      simp only [fr, ite_eq_left hg, mem_singleton]
    · simp only [fr, ite_eq_right hg]
      exact ih h.kid1 L hL
  | two n S T t r iht ihr =>
    intro L hL
    by_cases hg : gd j (two n S T t r)
    · refine ⟨n.X, ?_, (num_lf h L hL).1⟩
      simp only [fr, ite_eq_left hg, mem_singleton]
    · simp only [fr, ite_eq_right hg]
      rcases mem_union.1 hL with hL | hL
      · obtain ⟨D, hD, h1⟩ := iht h.kidl L hL
        exact ⟨D, mem_union_left _ hD, h1⟩
      · obtain ⟨D, hD, h1⟩ := ihr h.kidr L hL
        exact ⟨D, mem_union_right _ hD, h1⟩

/-- a token lies in no leaf below -/
theorem own_tk_lv (hj : j < l) {t : Tr V} (h : Ok c P χ t) (hn : ∀ n, t ≠ leaf n) {x : V} (hx : x ∈ tk j t) : lv x t = 0 := by
  by_contra h0
  obtain ⟨L, hL, hxL⟩ := num_lv_pos.1 (Nat.one_le_iff_ne_zero.2 h0)
  have hno := (own_mem_tk.1 hx).2
  cases t with
  | leaf n => exact hn n rfl
  | dead n => exact notMem_empty _ hL
  | one n S T t =>
    obtain ⟨D, hD, h1⟩ := own_lf_fr hj h.kid1 L hL
    exact hno D hD (h1 hxL)
  | two n S T t r =>
    rcases mem_union.1 hL with hL | hL
    · obtain ⟨D, hD, h1⟩ := own_lf_fr hj h.kidl L hL
      exact hno D (mem_union_left _ hD) (h1 hxL)
    · obtain ⟨D, hD, h1⟩ := own_lf_fr hj h.kidr L hL
      exact hno D (mem_union_right _ hD) (h1 hxL)

open Classical in
/-- pairs that could be excluded twice -/
noncomputable def Dbl (p : ℕ) (R : Tr V) : Finset (V × V) := univ.filter fun e => ∃ D, SP p R e.2 D ∧ 1 ≤ de e.1 D

theorem own_dbl (hc : 1 ≤ c) (p : ℕ) {R : Tr V} (h : Ok c P χ R) : (Dbl p R).card ≤ (c - 1) * p * nb R := by
  classical
  refine num_SP hc p (fun D => univ.filter fun x => 1 ≤ de x D) h (fun D _ => ?_) _ fun e he => ?_
  · unfold rh dl
    refine le_trans ?_ (Nat.le_add_left _ _)
    rw [card_filter]
    refine sum_le_sum fun x _ => ?_
    split_ifs <;> omega
  · obtain ⟨D, h1, h2⟩ := (mem_filter.1 he).2
    exact ⟨D, h1, mem_filter.2 ⟨mem_univ _, h2⟩⟩

/-- the inequality at one good node -/
theorem own_node (hj : j < l) {G : SimpleGraph V} {p : ℕ} {R A : Tr V} (hR : Ok c P χ R) (hA : Sub A R) {J : Finset V}
    (hJ : ∀ v, v ∈ J ↔ lv v R = 0) (hg : gd j A) (hn : ∀ n, A ≠ leaf n) {K : Finset V}
    (hK : ∀ u ∈ K, ∃ D, SP p R u D ∧ Sub A D) :
    (Out G p R J ∩ cr χ j A).card + c * (tk j A).card ≤ (cr χ j A).card + (lo χ j A).card +
      (Dbl p R ∩ (cr χ j A ∪ lo χ j A)).card + c * ((tk j A ∩ J) \ K).card := by
  classical
  have hO := hR.sub hA
  set E := cr χ j A ∪ lo χ j A with hE
  set O := Out G p R J with hOdef
  have hEs : ∀ u v, (u, v) ∈ E → (v, u) ∈ E := fun u v h => by
    rcases mem_union.1 h with h | h
    · exact mem_union_left _ (own_cr_symm A h)
    · exact mem_union_right _ (own_lo_symm A h)
  have hEX : ∀ e ∈ E, e.1 ∈ A.nd.X ∧ e.2 ∈ A.nd.X := fun e h => by
    rcases mem_union.1 h with h | h
    · exact hO.loc.inX _ _ (own_mem_cp.1 (own_cr_cp hO h)).1
    · exact hO.loc.inX _ _ (own_mem_cp.1 (own_lo_cp hO h)).1
  have hdeg : ∀ u ∈ tk j A, c ≤ (univ.filter fun v => (u, v) ∈ E).card := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := own_mem_tk.1 hu
    refine (own_deg (hO.loc.cc j hj hg) hu1).trans (card_le_card fun v hv => ?_)
    have h1 := (mem_filter.1 hv).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases own_cover_root hO hn (own_mem_cp.2 h1 : (u, v) ∈ cp χ A.nd.F j) with h2 | ⟨D, hD, h2, -⟩
    · exact mem_union.2 h2
    · exact absurd h2 (hu2 D hD)
  set T1 := tk j A \ J with hT1
  set T2 := (tk j A ∩ J) ∩ K with hT2
  set H1 := E.filter fun e => e.1 ∈ T1 with hH1
  set H2 := E.filter fun e => e.2 ∈ T2 with hH2
  have c1 : c * T1.card ≤ H1.card := by
    have : H1 = T1.biUnion fun u => (univ.filter fun v => (u, v) ∈ E).image (Prod.mk u) := by
      ext ⟨u, v⟩
      simp only [hH1, mem_filter, mem_biUnion, mem_image, mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨u, h2, v, h1, rfl, rfl⟩
      · rintro ⟨u', h2, v', h1, rfl, rfl⟩; exact ⟨h1, h2⟩
    rw [this, card_biUnion]
    · rw [mul_comm, ← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun u hu => ?_
      rw [card_image_of_injective _ (Prod.mk_right_injective u)]
      exact hdeg u (mem_sdiff.1 hu).1
    · intro u _ u' _ hne
      refine disjoint_left.2 fun e h1 h2 => hne ?_
      obtain ⟨_, _, rfl⟩ := mem_image.1 h1
      obtain ⟨_, _, h3⟩ := mem_image.1 h2
      exact (Prod.mk.inj h3).1.symm
  have c2 : c * T2.card ≤ H2.card := by
    have : H2 = T2.biUnion fun u => (univ.filter fun v => (u, v) ∈ E).image (fun v => (v, u)) := by
      ext ⟨v, u⟩
      simp only [hH2, mem_filter, mem_biUnion, mem_image, mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨u, h2, v, hEs _ _ h1, rfl, rfl⟩
      · rintro ⟨u', h2, v', h1, rfl, rfl⟩; exact ⟨hEs _ _ h1, h2⟩
    rw [this, card_biUnion]
    · rw [mul_comm, ← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun u hu => ?_
      rw [card_image_of_injective _ (Prod.mk_left_injective u)]
      exact hdeg u (mem_inter.1 (mem_inter.1 hu).1).1
    · intro u _ u' _ hne
      refine disjoint_left.2 fun e h1 h2 => hne ?_
      obtain ⟨_, _, rfl⟩ := mem_image.1 h1
      obtain ⟨_, _, h3⟩ := mem_image.1 h2
      exact (Prod.mk.inj h3).2.symm
  have hde : ∀ x ∈ tk j A, 1 ≤ de x A := fun x hx => by
    have h1 := num_in hO (own_mem_tk.1 hx).1
    have h2 := own_tk_lv hj hO hn hx
    omega
  have c3 : H1 ∩ H2 ⊆ Dbl p R ∩ E := by
    intro e he
    rw [mem_inter, mem_filter, mem_filter] at he
    obtain ⟨⟨h1, h2⟩, -, h3⟩ := he
    obtain ⟨D, hD, hAD⟩ := hK e.2 (mem_inter.1 h3).2
    refine mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, D, hD, ?_⟩, h1⟩
    exact (hde e.1 (mem_sdiff.1 h2).1).trans (own_de_mono hAD _)
  have c4 : Disjoint O (H1 ∪ H2) := by
    refine disjoint_left.2 fun e he he' => ?_
    have hEx := (mem_filter.1 he).2.2.1
    rcases mem_union.1 he' with h | h
    · obtain ⟨h1, h2⟩ := mem_filter.1 h
      rw [mem_sdiff] at h2
      refine hEx (Or.inl ⟨h2.2, ?_⟩)
      have h3 := hde e.1 h2.1
      have h4 := own_de_mono hA e.1
      have h5 := num_in hR (num_sub_X hR hA (own_mem_tk.1 h2.1).1)
      have h6 := h2.2
      rw [hJ] at h6
      omega
    · obtain ⟨h1, h2⟩ := mem_filter.1 h
      rw [mem_inter, mem_inter] at h2
      obtain ⟨D, hD, hAD⟩ := hK e.2 h2.2
      exact hEx (Or.inr ⟨h2.1.2, D, hD, num_sub_X (hR.sub (low_SP_sub hD)) hAD (hEX e h1).1⟩)
  have c5 : (O ∩ cr χ j A).card + (H1 ∪ H2).card ≤ (cr χ j A).card + (lo χ j A).card := by
    have h1 : (H1 ∪ H2).card ≤ ((H1 ∪ H2) ∩ cr χ j A).card + (lo χ j A).card := by
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      intro e he
      have h2 : e ∈ E := (mem_union.1 he).elim (fun h => (mem_filter.1 h).1) fun h => (mem_filter.1 h).1
      rcases mem_union.1 h2 with h2 | h2
      · exact mem_union_left _ (mem_inter.2 ⟨he, h2⟩)
      · exact mem_union_right _ h2
    have h2 : (O ∩ cr χ j A).card + ((H1 ∪ H2) ∩ cr χ j A).card ≤ (cr χ j A).card := by
      rw [← card_union_of_disjoint (c4.mono inter_subset_left inter_subset_left)]
      exact card_le_card (union_subset inter_subset_right inter_subset_right)
    omega
  have c6 := card_union_add_card_inter H1 H2
  have c7 := card_le_card c3
  have c8 : (tk j A).card = T1.card + T2.card + ((tk j A ∩ J) \ K).card := by
    have t1 := card_sdiff_add_card_inter (tk j A) J
    have t2 := card_sdiff_add_card_inter (tk j A ∩ J) K
    rw [hT1, hT2]
    omega
  rw [c8, mul_add, mul_add]
  omega

/-- the sum over all good nodes -/
theorem own_total (hj : j < l) {G : SimpleGraph V} {p : ℕ} {R A : Tr V} (hR : Ok c P χ R) (hA : Sub A R) {J : Finset V}
    (hJ : ∀ v, v ∈ J ↔ lv v R = 0) {K : Finset V} (hK : ∀ u ∈ K, ∃ D, SP p R u D ∧ Sub A D) :
    osum j (fun A => (Out G p R J ∩ cr χ j A).card) A + c * osum j (fun A => (tk j A).card) A ≤
      osum j (fun A => (cr χ j A).card) A + osum j (fun A => (lo χ j A).card) A +
      osum j (fun A => (Dbl p R ∩ (cr χ j A ∪ lo χ j A)).card) A + c * unc p J j K A := by
  induction A generalizing K with
  | leaf n => simp [osum, unc]
  | dead n =>
    by_cases hg : gd j (dead n)
    · have := own_node (G := G) hj hR hA hJ hg (fun _ => by simp) hK
      simp only [osum, unc, ite_eq_left hg]
      exact this
    · simp [osum, unc, ite_eq_right hg]
  | one n S T t ih =>
    have s1 : Sub t (one n S T t) := Sub.one _ _ _ (Sub.refl _)
    have h1 := ih (num_sub_trans s1 hA) (K := K) fun u hu => by
      obtain ⟨D, h1, h2⟩ := hK u hu
      exact ⟨D, h1, num_sub_trans s1 h2⟩
    by_cases hg : gd j (one n S T t)
    · have := own_node (G := G) hj hR hA hJ hg (fun _ => by simp) hK
      simp only [osum, unc, ite_eq_left hg, mul_add]
      omega
    · simp only [osum, unc, ite_eq_right hg, zero_add]
      exact h1
  | two n S T t r iht ihr =>
    have s1 : Sub t (two n S T t r) := Sub.left _ _ _ _ (Sub.refl _)
    have s2 : Sub r (two n S T t r) := Sub.right _ _ _ _ (Sub.refl _)
    have h1 := iht (num_sub_trans s1 hA) (K := if rh t ≤ p then K ∪ (S ∩ T) else K) fun u hu => by
      have h0 : u ∈ K → ∃ D, SP p R u D ∧ Sub t D := fun hu => by
        obtain ⟨D, h1, h2⟩ := hK u hu
        exact ⟨D, h1, num_sub_trans s1 h2⟩
      split_ifs at hu with hp
      · rcases mem_union.1 hu with hu | hu
        · exact h0 hu
        · exact ⟨t, ⟨n, S, T, t, r, hA, hu, Or.inl ⟨rfl, hp⟩⟩, Sub.refl _⟩
      · exact h0 hu
    have h2 := ihr (num_sub_trans s2 hA) (K := if ¬ rh t ≤ p ∧ rh r ≤ p then K ∪ (S ∩ T) else K) fun u hu => by
      have h0 : u ∈ K → ∃ D, SP p R u D ∧ Sub r D := fun hu => by
        obtain ⟨D, h1, h2⟩ := hK u hu
        exact ⟨D, h1, num_sub_trans s2 h2⟩
      split_ifs at hu with hp
      · rcases mem_union.1 hu with hu | hu
        · exact h0 hu
        · exact ⟨r, ⟨n, S, T, t, r, hA, hu, Or.inr ⟨rfl, hp⟩⟩, Sub.refl _⟩
      · exact h0 hu
    by_cases hg : gd j (two n S T t r)
    · have := own_node (G := G) hj hR hA hJ hg (fun _ => by simp) hK
      simp only [osum, unc, ite_eq_left hg, mul_add]
      omega
    · simp only [osum, unc, ite_eq_right hg, zero_add, mul_add]
      omega

theorem own_arith {c n κ J Λ τ own s f z o u L D b nb bg O : ℕ} (hc : 2 ≤ c)
    (h1 : o + c * τ ≤ own + L + D + c * u)
    (h2 : own + 2 * c * f + 2 * Λ ≤ 2 * c * κ + 2 * (c - 1) * τ + 2 * s + 2 * c * z)
    (h3 : s ≤ n + (c - 1) * f) (h4 : τ + Λ ≤ n + b) (h5 : b ≤ (c - 1) * nb) (h6 : u ≤ J + (c - 1) * bg) (h7 : n ≤ J + Λ)
    (h8 : O ≤ o + L) :
    O ≤ 2 * c * (κ + J) + (c - 1) * (c - 2) * nb + c * (c - 1) * bg + 2 * c * z + 2 * L + D := by
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 2 := ⟨c - 2, by omega⟩
  simp only [show d + 2 - 1 = d + 1 by omega, Nat.add_sub_cancel] at *
  have e1 := Nat.mul_le_mul_left d h4
  have e2 := Nat.mul_le_mul_left d h5
  have e3 := Nat.mul_le_mul_left (d + 2) h6
  have e4 := Nat.mul_le_mul_left (d + 2) h7
  zify at *
  nlinarith

/-- **Upper bound.** -/
theorem upper (hc : 2 ≤ c) (hP : 2 * c ≤ P) {R : Tr V} (hR : Ok c P χ R) (hz : ∀ j < l, zc χ j R = ∅) {G : SimpleGraph V}
    (hF : R.nd.F = G) {J : Finset V} (hJ : ∀ v, v ∈ J ↔ lv v R = 0) (p : ℕ) :
    P * (Out G p R J).card ≤ P * (l * (2 * c * (ka R + J.card) + (c - 1) * (c - 2) * nb R + c * (c - 1) * bg p R)) +
      2 * c * (l * dl R) + 2 * (P * (2 * P * dl R + c * c * nb R)) + P * ((c - 1) * p * nb R) := by
  classical
  set O := Out G p R J with hO
  have h1 : ∀ j ∈ range l, (O ∩ cp χ G j).card ≤ (2 * c * (ka R + J.card) + (c - 1) * (c - 2) * nb R + c * (c - 1) * bg p R) +
      2 * c * zj j R + 2 * ll χ j R + (Dbl p R ∩ cp χ G j).card := by
    intro j hj
    have hj := mem_range.1 hj
    have a1 := own_total (G := G) (p := p) hj hR (Sub.refl R) hJ (K := ∅) fun u hu => absurd hu (notMem_empty _)
    have a2 := own_own hc hP hj hR
    have a3 := own_tau hj hR
    have a4 := num_bb (by omega) hR
    have a5 := own_unc (by omega) hj p J hR ∅
    have a6 := num_J (J := J) (t := R) fun v hv => by rw [hJ] at hv; omega
    have a7 := own_ll (χ := χ) (j := j) R
    have a8 := own_pack (j := j) (Dbl p R) hR
    have a9 := own_decomp (j := j) O hR fun e he L hL => (mem_filter.1 he).2.2.2 L hL
    rw [hz j hj, inter_empty, card_empty, hF] at a9
    rw [hF] at a8
    have b1 : ∑ D ∈ fr j R, D.card ≤ (Uf j R).card + (c - 1) * (fr j R).card := by
      rcases (fr j R).eq_empty_or_nonempty with he | hne
      · rw [he]; simp
      · exact (Nat.le_add_right _ _).trans (own_TT_fr (by omega) hj hR (fr j R) Subset.rfl hne)
    have b2 : (Uf j R).card ≤ Fintype.card V := card_le_univ _
    have b3 : ((J \ ∅) ∩ Uf j R).card ≤ J.card := card_le_card (inter_subset_left.trans sdiff_subset)
    refine own_arith (n := Fintype.card V) (Λ := ∑ v, lv v R) (τ := osum j (fun A => (tk j A).card) R)
      (own := osum j (fun A => (cr χ j A).card) R) (s := ∑ D ∈ fr j R, D.card) (f := (fr j R).card)
      (o := osum j (fun A => (O ∩ cr χ j A).card) R) (u := unc p J j ∅ R) (b := ∑ v, bb v R) hc ?_ a2 ?_ ?_ a4 ?_ a6 ?_
    · refine a1.trans ?_
      have : osum j (fun A => (lo χ j A).card) R ≤ ll χ j R := by omega
      have : osum j (fun A => (Dbl p R ∩ (cr χ j A ∪ lo χ j A)).card) R ≤ (Dbl p R ∩ cp χ G j).card := by omega
      omega
    · omega
    · omega
    · omega
    · omega
  have h2 : O.card ≤ ∑ j ∈ range l, (O ∩ cp χ G j).card := by
    refine le_trans (card_le_card ?_) card_biUnion_le
    intro e he
    have h3 := (mem_filter.1 he).2.1
    exact mem_biUnion.2 ⟨χ s(e.1, e.2), mem_range.2 (χ s(e.1, e.2)).2, mem_inter.2 ⟨he, own_mem_cp.2 ⟨h3, rfl⟩⟩⟩
  have h3 := h2.trans (sum_le_sum h1)
  have h4 : ∑ j ∈ range l, (Dbl p R ∩ cp χ G j).card ≤ (Dbl p R).card := by
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.2 fun j _ => inter_subset_left)
    · intro i _ j _ hij
      refine disjoint_left.2 fun e h1 h2 => hij ?_
      rw [← (own_mem_cp.1 (mem_inter.1 h1).2).2, (own_mem_cp.1 (mem_inter.1 h2).2).2]
  have h5 := own_dbl (by omega) p hR
  have h6 := own_ll_sum (by omega) hR
  have h7 : P * ∑ j ∈ range l, zj j R ≤ l * dl R := by
    rw [mul_sum]
    refine (sum_le_card_nsmul _ _ (dl R) fun j hj => (own_zj (mem_range.1 hj) hR).1).trans ?_
    rw [card_range, smul_eq_mul]
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum] at h3
  have h8 := Nat.mul_le_mul_left P h3
  have h9 := Nat.mul_le_mul_left P (h4.trans h5)
  have h10 := Nat.mul_le_mul_left P h6
  have h11 := Nat.mul_le_mul_left (2 * c) h7
  have e : P * (2 * c * ∑ j ∈ range l, zj j R) = 2 * c * (P * ∑ j ∈ range l, zj j R) := by ring
  linarith

end AllN
