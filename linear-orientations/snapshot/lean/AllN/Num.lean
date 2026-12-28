import AllN.Tr

/-! # Numbers attached to split trees -/

open Finset Packing HighConn

namespace AllN

variable {V : Type*} [Fintype V] [DecidableEq V] {c P l : ℕ} {χ : Sym2 V → Fin l}

open Tr

omit [Fintype V] in
theorem num_sub_trans {A B C : Tr V} (h : Sub A B) (h' : Sub B C) : Sub A C := by
  induction h' with
  | refl => exact h
  | one n S T _ ih => exact Sub.one n S T ih
  | left n S T r _ ih => exact Sub.left n S T r ih
  | right n S T t _ ih => exact Sub.right n S T t ih

theorem Ok.sub {A t : Tr V} (h : Ok c P χ t) (hA : Sub A t) : Ok c P χ A := fun B hB => h B (num_sub_trans hB hA)

theorem Ok.loc {t : Tr V} (h : Ok c P χ t) : Loc c P χ t := h t (Sub.refl t)

theorem Ok.kid1 {n : Nd V} {S T : Finset V} {t : Tr V} (h : Ok c P χ (one n S T t)) : Ok c P χ t :=
  h.sub (Sub.one n S T (Sub.refl t))

theorem Ok.kidl {n : Nd V} {S T : Finset V} {t r : Tr V} (h : Ok c P χ (two n S T t r)) : Ok c P χ t :=
  h.sub (Sub.left n S T r (Sub.refl t))

theorem Ok.kidr {n : Nd V} {S T : Finset V} {t r : Tr V} (h : Ok c P χ (two n S T t r)) : Ok c P χ r :=
  h.sub (Sub.right n S T t (Sub.refl r))

theorem num_out {t : Tr V} (h : Ok c P χ t) {v : V} (hv : v ∉ t.nd.X) : lv v t = 0 ∧ bb v t = 0 ∧ de v t = 0 := by
  induction t with
  | leaf n => exact ⟨ite_eq_right hv, rfl, rfl⟩
  | dead n => exact ⟨rfl, rfl, ite_eq_right hv⟩
  | one n S T t ih =>
    obtain ⟨hs, -, hX, -⟩ := h.loc.shape
    have hv' : v ∉ S ∪ T := by rw [hs.un]; exact hv
    rw [mem_union, not_or] at hv'
    obtain ⟨a, b, d⟩ := ih h.kid1 (by rw [hX]; exact hv'.1)
    exact ⟨a, b, by simp only [de]; rw [ite_eq_right (fun hh => hv'.2 (mem_sdiff.1 hh).1), d]⟩
  | two n S T t r iht ihr =>
    obtain ⟨hs, -, hX, -, hX', -⟩ := h.loc.shape
    have hv' : v ∉ S ∪ T := by rw [hs.un]; exact hv
    rw [mem_union, not_or] at hv'
    obtain ⟨a, b, d⟩ := iht h.kidl (by rw [hX]; exact hv'.1)
    obtain ⟨a', b', d'⟩ := ihr h.kidr (by rw [hX']; exact hv'.2)
    exact ⟨by simp only [lv]; omega, by simp only [bb]; rw [ite_eq_right (fun hh => hv'.2 (mem_inter.1 hh).2)]; omega,
      by simp only [de]; omega⟩

theorem num_in {t : Tr V} (h : Ok c P χ t) {v : V} (hv : v ∈ t.nd.X) : de v t + lv v t = 1 + bb v t := by
  induction t with
  | leaf n => simp only [de, lv, bb]; rw [ite_eq_left (show v ∈ n.X from hv)]
  | dead n => simp only [de, lv, bb]; rw [ite_eq_left (show v ∈ n.X from hv)]
  | one n S T t ih =>
    obtain ⟨hs, -, hX, -⟩ := h.loc.shape
    have hv' : v ∈ S ∪ T := by rw [hs.un]; exact hv
    simp only [de, lv, bb]
    by_cases hS : v ∈ S
    · have := ih h.kid1 (by rw [hX]; exact hS)
      rw [ite_eq_right (fun hh => (mem_sdiff.1 hh).2 hS)]; omega
    · obtain ⟨a, b, d⟩ := num_out h.kid1 (v := v) (by rw [hX]; exact hS)
      rw [ite_eq_left (mem_sdiff.2 ⟨(mem_union.1 hv').resolve_left hS, hS⟩)]; omega
  | two n S T t r iht ihr =>
    obtain ⟨hs, -, hX, -, hX', -⟩ := h.loc.shape
    have hv' : v ∈ S ∪ T := by rw [hs.un]; exact hv
    simp only [de, lv, bb]
    by_cases hS : v ∈ S <;> by_cases hT : v ∈ T
    · have := iht h.kidl (by rw [hX]; exact hS)
      have := ihr h.kidr (by rw [hX']; exact hT)
      rw [ite_eq_left (mem_inter.2 ⟨hS, hT⟩)]; omega
    · have := iht h.kidl (by rw [hX]; exact hS)
      obtain ⟨a, b, d⟩ := num_out h.kidr (v := v) (by rw [hX']; exact hT)
      rw [ite_eq_right (fun hh => hT (mem_inter.1 hh).2)]; omega
    · have := ihr h.kidr (by rw [hX']; exact hT)
      obtain ⟨a, b, d⟩ := num_out h.kidl (v := v) (by rw [hX]; exact hS)
      rw [ite_eq_right (fun hh => hS (mem_inter.1 hh).1)]; omega
    · exact absurd hv' (by rw [mem_union]; tauto)

theorem num_ite_sum (A : Finset V) : ∑ v : V, (if v ∈ A then 1 else 0) = A.card := by
  rw [← card_filter]; congr 1; ext; simp

/-- total: deaths plus leaf sizes -/
theorem num_total {t : Tr V} (h : Ok c P χ t) : dl t + ∑ v, lv v t = t.nd.X.card + ∑ v, bb v t := by
  unfold dl
  rw [← num_ite_sum t.nd.X, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ t.nd.X
  · rw [ite_eq_left hv]; exact num_in h hv
  · obtain ⟨a, b, d⟩ := num_out h hv
    rw [ite_eq_right hv]; omega

theorem num_bb (hc : 1 ≤ c) {t : Tr V} (h : Ok c P χ t) : ∑ v, bb v t ≤ (c - 1) * nb t := by
  induction t with
  | leaf n => simp [bb]
  | dead n => simp [bb]
  | one n S T t ih => exact ih h.kid1
  | two n S T t r iht ihr =>
    have h1 := iht h.kidl
    have h2 := ihr h.kidr
    have h3 := h.loc.shape.1.cap
    simp only [bb, nb, sum_add_distrib, num_ite_sum]
    rw [mul_add, mul_add]
    omega

theorem num_count (t : Tr V) : nb t + 1 = ka t + z0 t := by
  induction t with
  | leaf n => rfl
  | dead n => rfl
  | one n S T t ih => exact ih
  | two n S T t r iht ihr => simp only [nb, ka, z0]; omega

theorem num_dl_one (n : Nd V) (S T : Finset V) (t : Tr V) : dl (one n S T t) = (T \ S).card + dl t := by
  unfold dl
  simp only [de, sum_add_distrib, num_ite_sum]

theorem num_dl_two (n : Nd V) (S T : Finset V) (t r : Tr V) : dl (two n S T t r) = dl t + dl r := by
  unfold dl
  simp only [de, sum_add_distrib]

theorem num_dl_dead (n : Nd V) : dl (dead n) = n.X.card := num_ite_sum n.X

theorem num_z0 {t : Tr V} (h : Ok c P χ t) : P * z0 t ≤ dl t := by
  induction t with
  | leaf n => simp [z0]
  | dead n => rw [num_dl_dead]; simpa [z0] using (show P ≤ n.X.card from h.loc.big.le)
  | one n S T t ih => rw [num_dl_one]; exact (ih h.kid1).trans (Nat.le_add_left _ _)
  | two n S T t r iht ihr =>
    rw [num_dl_two]; simp only [z0]; rw [mul_add]; exact Nat.add_le_add (iht h.kidl) (ihr h.kidr)

theorem num_bg (p : ℕ) (t : Tr V) : p * bg p t ≤ rh t ∧ (p < rh t → p * bg p t + p ≤ rh t) ∧ (rh t ≤ p → bg p t = 0) := by
  induction t with
  | leaf n => exact ⟨by simp [bg], fun h => by simpa [bg] using h.le, fun _ => rfl⟩
  | dead n => exact ⟨by simp [bg], fun h => by simpa [bg] using h.le, fun _ => rfl⟩
  | one n S T t ih =>
    obtain ⟨a, b, d⟩ := ih
    have e : rh (one n S T t) = rh t + (T \ S).card := by unfold rh; rw [num_dl_one]; simp only [ka]; omega
    have e2 : bg p (one n S T t) = bg p t := rfl
    rw [e, e2]
    refine ⟨by omega, fun h => ?_, fun h => d (by omega)⟩
    by_cases hp : p < rh t
    · have := b hp; omega
    · rw [d (by omega)]; omega
  | two n S T t r iht ihr =>
    obtain ⟨a, b, d⟩ := iht
    obtain ⟨a', b', d'⟩ := ihr
    have e : rh (two n S T t r) = rh t + rh r := by unfold rh; rw [num_dl_two]; simp only [ka]; omega
    have e2 : bg p (two n S T t r) = (if p < rh t ∧ p < rh r then 1 else 0) + (bg p t + bg p r) := rfl
    rw [e, e2]
    by_cases h1 : p < rh t <;> by_cases h2 : p < rh r
    · have := b h1; have := b' h2
      rw [ite_eq_left ⟨h1, h2⟩, mul_add, mul_add]
      refine ⟨by omega, fun h => by omega, fun h => by omega⟩
    · have := b h1; have := d' (by omega)
      rw [ite_eq_right (by tauto), mul_add, mul_add, this]
      refine ⟨by omega, fun h => by omega, fun h => by omega⟩
    · have := b' h2; have := d (by omega)
      rw [ite_eq_right (by tauto), mul_add, mul_add, this]
      refine ⟨by omega, fun h => by omega, fun h => by omega⟩
    · have h3 := d' (by omega); have h4 := d (by omega)
      rw [ite_eq_right (by tauto), mul_add, mul_add, h3, h4]
      refine ⟨by omega, fun h => by omega, fun h => by omega⟩

/-- vertices in no leaf -/
theorem num_J {t : Tr V} {J : Finset V} (hJ : ∀ v, v ∉ J → 1 ≤ lv v t) : Fintype.card V ≤ J.card + ∑ v, lv v t := by
  rw [← num_ite_sum J, ← sum_add_distrib, ← card_univ, card_eq_sum_ones]
  refine sum_le_sum fun v _ => ?_
  by_cases hv : v ∈ J
  · rw [ite_eq_left hv]; omega
  · have := hJ v hv; omega

/-! ### leaves -/

theorem num_lf {t : Tr V} (h : Ok c P χ t) : ∀ L ∈ lf t, L ⊆ t.nd.X ∧ P < L.card := by
  induction t with
  | leaf n => intro L hL; rw [mem_singleton.1 hL]; exact ⟨Subset.rfl, h.loc.big⟩
  | dead n => intro L hL; exact absurd hL (notMem_empty L)
  | one n S T t ih =>
    obtain ⟨hs, -, hX, -⟩ := h.loc.shape
    intro L hL
    obtain ⟨a, b⟩ := ih h.kid1 L hL
    exact ⟨(hX ▸ a).trans (hs.un ▸ subset_union_left), b⟩
  | two n S T t r iht ihr =>
    obtain ⟨hs, -, hX, -, hX', -⟩ := h.loc.shape
    intro L hL
    rcases mem_union.1 hL with hL | hL
    · obtain ⟨a, b⟩ := iht h.kidl L hL
      exact ⟨(hX ▸ a).trans (hs.un ▸ subset_union_left), b⟩
    · obtain ⟨a, b⟩ := ihr h.kidr L hL
      exact ⟨(hX' ▸ a).trans (hs.un ▸ subset_union_right), b⟩

theorem num_lf_card (hP : c ≤ P) {t : Tr V} (h : Ok c P χ t) : (lf t).card = ka t := by
  induction t with
  | leaf n => rfl
  | dead n => rfl
  | one n S T t ih => exact ih h.kid1
  | two n S T t r iht ihr =>
    obtain ⟨hs, -, hX, -, hX', -⟩ := h.loc.shape
    simp only [lf, ka]
    rw [card_union_of_disjoint, iht h.kidl, ihr h.kidr]
    refine disjoint_left.2 fun L hL hL' => ?_
    obtain ⟨a, b⟩ := num_lf h.kidl L hL
    obtain ⟨a', -⟩ := num_lf h.kidr L hL'
    have := card_le_card (subset_inter (hX ▸ a) (hX' ▸ a'))
    have := hs.cap
    omega

theorem num_lf_lv (t : Tr V) (v : V) : ((lf t).filter (v ∈ ·)).card ≤ lv v t := by
  induction t with
  | leaf n =>
    simp only [lf, lv, filter_singleton]
    split_ifs <;> simp
  | dead n => simp [lf]
  | one n S T t ih => exact ih
  | two n S T t r iht ihr =>
    simp only [lf, lv, filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add iht ihr)

theorem num_lv_pos {t : Tr V} {v : V} : 1 ≤ lv v t ↔ ∃ L ∈ lf t, v ∈ L := by
  induction t with
  | leaf n =>
    simp only [lf, lv, mem_singleton, exists_eq_left]
    split_ifs with h <;> simp [h]
  | dead n => simp [lf, lv]
  | one n S T t ih => exact ih
  | two n S T t r iht ihr =>
    simp only [lf, lv, mem_union]
    constructor
    · intro h
      by_cases h1 : 1 ≤ lv v t
      · obtain ⟨L, hL, hv⟩ := iht.1 h1; exact ⟨L, Or.inl hL, hv⟩
      · obtain ⟨L, hL, hv⟩ := ihr.1 (by omega); exact ⟨L, Or.inr hL, hv⟩
    · rintro ⟨L, hL | hL, hv⟩
      · have := iht.2 ⟨L, hL, hv⟩; omega
      · have := ihr.2 ⟨L, hL, hv⟩; omega

theorem num_lf_mono {A t : Tr V} (h : Sub A t) {L : Finset V} (hL : L ∈ lf A) : L ∈ lf t := by
  induction h with
  | refl => exact hL
  | one n S T _ ih => exact ih
  | left n S T r _ ih => exact mem_union_left _ ih
  | right n S T t _ ih => exact mem_union_right _ ih

/-! ### subtrees -/

theorem num_sub_X {A t : Tr V} (h : Ok c P χ t) (hA : Sub A t) : A.nd.X ⊆ t.nd.X := by
  induction hA with
  | refl => exact Subset.rfl
  | one n S T _ ih =>
    obtain ⟨hs, -, hX, -⟩ := h.loc.shape
    exact (ih h.kid1).trans (by rw [hX]; show S ⊆ n.X; rw [← hs.un]; exact subset_union_left)
  | left n S T r _ ih =>
    obtain ⟨hs, -, hX, -, hX', -⟩ := h.loc.shape
    exact (ih h.kidl).trans (by rw [hX]; show S ⊆ n.X; rw [← hs.un]; exact subset_union_left)
  | right n S T t _ ih =>
    obtain ⟨hs, -, hX, -, hX', -⟩ := h.loc.shape
    exact (ih h.kidr).trans (by rw [hX']; show T ⊆ n.X; rw [← hs.un]; exact subset_union_right)

/-- Counting small pairs: if `g D` has at most `rh D` elements for every light part `D`, the pairs `(x,w)` with `w` in the overlap at a light part
`D` and `x ∈ g D` number at most `(c-1) p` per split. -/
theorem num_SP (hc : 1 ≤ c) {α : Type*} [Fintype α] [DecidableEq α] (p : ℕ) (g : Tr V → Finset α) {R : Tr V} (hR : Ok c P χ R)
    (hg : ∀ D, Sub D R → (g D).card ≤ rh D) (Z : Finset (α × V)) (hZ : ∀ e ∈ Z, ∃ D, SP p R e.2 D ∧ e.1 ∈ g D) :
    Z.card ≤ (c - 1) * p * nb R := by
  classical
  induction R generalizing Z with
  | leaf n =>
    have : Z = ∅ := eq_empty_of_forall_notMem fun e he => by
      obtain ⟨D, ⟨n', S, T, t, r, hs, -⟩, -⟩ := hZ e he
      cases hs
    simp [this]
  | dead n =>
    have : Z = ∅ := eq_empty_of_forall_notMem fun e he => by
      obtain ⟨D, ⟨n', S, T, t, r, hs, -⟩, -⟩ := hZ e he
      cases hs
    simp [this]
  | one n S T t ih =>
    refine ih hR.kid1 (fun D hD => hg D (Sub.one n S T hD)) Z fun e he => ?_
    obtain ⟨D, ⟨n', S', T', t', r', hs, h1⟩, h2⟩ := hZ e he
    cases hs with
    | one _ _ _ hs => exact ⟨D, ⟨n', S', T', t', r', hs, h1⟩, h2⟩
  | two n S T t r iht ihr =>
    have h1 := iht hR.kidl (fun D hD => hg D (Sub.left n S T r hD))
      (Z.filter fun e => ∃ D, SP p t e.2 D ∧ e.1 ∈ g D) fun e he => (mem_filter.1 he).2
    have h2 := ihr hR.kidr (fun D hD => hg D (Sub.right n S T t hD))
      (Z.filter fun e => ∃ D, SP p r e.2 D ∧ e.1 ∈ g D) fun e he => (mem_filter.1 he).2
    set D₀ : Finset α := if rh t ≤ p then g t else if rh r ≤ p then g r else ∅ with hD₀
    have hD₀c : D₀.card ≤ p := by
      rw [hD₀]
      split_ifs with h3 h4
      · exact (hg t (Sub.left n S T r (Sub.refl t))).trans h3
      · exact (hg r (Sub.right n S T t (Sub.refl r))).trans h4
      · simp
    have h3 : Z ⊆ (D₀ ×ˢ (S ∩ T)) ∪ ((Z.filter fun e => ∃ D, SP p t e.2 D ∧ e.1 ∈ g D) ∪
        (Z.filter fun e => ∃ D, SP p r e.2 D ∧ e.1 ∈ g D)) := by
      intro e he
      obtain ⟨D, ⟨n', S', T', t', r', hs, hw, hD⟩, hg2⟩ := hZ e he
      cases hs with
      | refl =>
        refine mem_union_left _ (mem_product.2 ⟨?_, hw⟩)
        rcases hD with ⟨rfl, h5⟩ | ⟨rfl, h5, h6⟩
        · rw [hD₀, ite_eq_left h5]; exact hg2
        · rw [hD₀, ite_eq_right h5, ite_eq_left h6]; exact hg2
      | left _ _ _ _ hs =>
        exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨he, D, ⟨n', S', T', t', r', hs, hw, hD⟩, hg2⟩))
      | right _ _ _ _ hs =>
        exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨he, D, ⟨n', S', T', t', r', hs, hw, hD⟩, hg2⟩))
    have h4 := (card_le_card h3).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    rw [card_product] at h4
    have h5 := hR.loc.shape.1.cap
    have h6 : D₀.card * (S ∩ T).card ≤ p * (c - 1) := Nat.mul_le_mul hD₀c (by omega)
    simp only [nb]
    have h7 : (c - 1) * p * (nb t + nb r + 1) = (c - 1) * p * nb t + (c - 1) * p * nb r + p * (c - 1) := by ring
    omega

end AllN
