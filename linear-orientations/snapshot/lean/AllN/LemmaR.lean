import HighConn.LemmaK

/-! # Lemma R: critical edges relative to overlapping units, with the gain from the overlaps -/

set_option linter.unusedSectionVars false

open Finset Packing HighConn

namespace AllN

variable {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ}

theorem r_mem_opairs {M : SimpleGraph V} {X : Finset V} {u v : V} : (u, v) ∈ opairs M X ↔ u ∈ X ∧ v ∈ X ∧ M.Adj u v := by
  simp [opairs, and_assoc]

/-- `(I, O)` is a biset with interior `I ≠ ∅` avoiding `D0`, biset function at most `c`, that splits no unit of `𝒰`. -/
structure RGood (c : ℕ) (H : SimpleGraph V) (A D0 : Finset V) (𝒰 : Finset (Finset V)) (Y : Finset V × Finset V) : Prop where
  sub : Y.1 ⊆ Y.2
  subA : Y.2 ⊆ A
  ne : Y.1.Nonempty
  dis : Disjoint D0 Y.1
  g : lkg H A Y.1 Y.2 ≤ c
  unit : ∀ D ∈ 𝒰, D ⊆ Y.2 ∨ Disjoint D Y.1

variable {H : SimpleGraph V} {A D0 : Finset V} {𝒰 : Finset (Finset V)}

theorem RGood.wall {Y : Finset V × Finset V} (h : RGood c H A D0 𝒰 Y) : (Y.2 \ Y.1).card ≤ c := by
  have := h.g
  unfold lkg at this
  omega

/-- A large set in both outer parts, or avoiding both interiors, lies in both walls: impossible if it has more than `2c` vertices. -/
theorem r_two_walls {Y Z : Finset V × Finset V} (hY : RGood c H A D0 𝒰 Y) (hZ : RGood c H A D0 𝒰 Z) {D : Finset V}
    (hD : 2 * c + 1 ≤ D.card) (h : ∀ x ∈ D, x ∈ Y.2 \ Y.1 ∨ x ∈ Z.2 \ Z.1) : False := by
  have h1 : D ⊆ (Y.2 \ Y.1) ∪ (Z.2 \ Z.1) := fun x hx => mem_union.2 (h x hx)
  have h2 := card_le_card h1
  have h3 := card_union_le (Y.2 \ Y.1) (Z.2 \ Z.1)
  have := hY.wall
  have := hZ.wall
  omega

/-- Strict submodularity when an edge entering one of the bisets enters neither the intersection nor the union. -/
theorem r_submod_lt {I O I' O' : Finset V} (hI : I ⊆ O) (hI' : I' ⊆ O') {e : V × V}
    (he : e ∈ lkE H A I O ∨ e ∈ lkE H A I' O') (h1 : e ∉ lkE H A (I ∩ I') (O ∩ O')) (h2 : e ∉ lkE H A (I ∪ I') (O ∪ O')) :
    lkg H A (I ∩ I') (O ∩ O') + lkg H A (I ∪ I') (O ∪ O') < lkg H A I O + lkg H A I' O' := by
  have h1 : (lkE H A (I ∩ I') (O ∩ O') ∪ lkE H A (I ∪ I') (O ∪ O')).card < (lkE H A I O ∪ lkE H A I' O').card := by
    refine card_lt_card ⟨?_, fun hh => ?_⟩
    · rintro ⟨a, b⟩ h
      simp only [mem_union, lk_mem_E, mem_inter] at h ⊢
      tauto
    · have := hh (mem_union.2 he)
      rw [mem_union] at this
      tauto
  have h2 : (lkE H A (I ∩ I') (O ∩ O') ∩ lkE H A (I ∪ I') (O ∪ O')).card ≤ (lkE H A I O ∩ lkE H A I' O').card := by
    refine card_le_card ?_
    rintro ⟨a, b⟩ h
    simp only [mem_union, lk_mem_E, mem_inter] at h ⊢
    tauto
  have h3 := card_union_add_card_inter (lkE H A (I ∩ I') (O ∩ O')) (lkE H A (I ∪ I') (O ∪ O'))
  have h4 := card_union_add_card_inter (lkE H A I O) (lkE H A I' O')
  have h5 := card_union_add_card_inter I I'
  have h6 := card_union_add_card_inter O O'
  unfold lkg
  rw [card_sdiff_of_subset hI, card_sdiff_of_subset hI', card_sdiff_of_subset (inter_subset_inter hI hI'),
    card_sdiff_of_subset (union_subset_union hI hI')]
  have h7 := card_le_card hI
  have h8 := card_le_card hI'
  have h9 := card_le_card (inter_subset_inter hI hI')
  have h10 := card_le_card (union_subset_union hI hI')
  omega

/-- Uncrossing two good bisets whose interiors meet. -/
theorem r_uncross (hH : CC c H A) (hD0A : D0 ⊆ A) (hD0 : 2 * c + 1 ≤ D0.card) {Y Z : Finset V × Finset V}
    (hY : RGood c H A D0 𝒰 Y) (hZ : RGood c H A D0 𝒰 Z) (hm : (Y.1 ∩ Z.1).Nonempty) :
    RGood c H A D0 𝒰 (Y.1 ∩ Z.1, Y.2 ∩ Z.2) ∧ RGood c H A D0 𝒰 (Y.1 ∪ Z.1, Y.2 ∪ Z.2) ∧
      ∀ e, (e ∈ lkE H A Y.1 Y.2 ∨ e ∈ lkE H A Z.1 Z.2) →
        e ∈ lkE H A (Y.1 ∩ Z.1) (Y.2 ∩ Z.2) ∨ e ∈ lkE H A (Y.1 ∪ Z.1) (Y.2 ∪ Z.2) := by
  have hout : (A \ (Y.2 ∪ Z.2)).Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hh
    refine r_two_walls hY hZ hD0 fun x hx => ?_
    have h1 := mem_union.1 (hh (hD0A hx))
    have h2 := disjoint_left.1 hY.dis hx
    have h3 := disjoint_left.1 hZ.dis hx
    simp only [mem_sdiff]
    tauto
  have s1 := lk_le_g hH hm (inter_subset_inter hY.sub hZ.sub) (inter_subset_left.trans hY.subA)
    (hout.mono (sdiff_subset_sdiff Subset.rfl (inter_subset_left.trans subset_union_left)))
  have s2 := lk_le_g hH (A := Y.1 ∪ Z.1) (hm.mono (inter_subset_left.trans subset_union_left))
    (union_subset_union hY.sub hZ.sub) (union_subset hY.subA hZ.subA) hout
  have s0 := lk_submod (H := H) (X := A) hY.sub hZ.sub
  have g1 := hY.g
  have g2 := hZ.g
  refine ⟨⟨inter_subset_inter hY.sub hZ.sub, inter_subset_left.trans hY.subA, hm, hY.dis.mono_right inter_subset_left,
      by dsimp only; omega, fun D hD => ?_⟩,
    ⟨union_subset_union hY.sub hZ.sub, union_subset hY.subA hZ.subA, hm.mono (inter_subset_left.trans subset_union_left),
      disjoint_union_right.2 ⟨hY.dis, hZ.dis⟩, by dsimp only; omega, fun D hD => ?_⟩, fun e he => ?_⟩
  · rcases hY.unit D hD with h | h
    · rcases hZ.unit D hD with h' | h'
      · exact Or.inl (subset_inter h h')
      · exact Or.inr (h'.mono_right inter_subset_right)
    · exact Or.inr (h.mono_right inter_subset_left)
  · rcases hY.unit D hD with h | h
    · exact Or.inl (h.trans subset_union_left)
    · rcases hZ.unit D hD with h' | h'
      · exact Or.inl (h'.trans subset_union_right)
      · exact Or.inr (disjoint_union_right.2 ⟨h, h'⟩)
  · by_contra hcon
    push Not at hcon
    have := r_submod_lt hY.sub hZ.sub he hcon.1 hcon.2
    omega

/-- `Y` is nested in `Z`. -/
def RLe (Y Z : Finset V × Finset V) : Prop := Y.1 ⊆ Z.1 ∧ Y.2 ⊆ Z.2

/-- Any two members are nested or have disjoint interiors. -/
def RLam (𝒴 : Finset (Finset V × Finset V)) : Prop := ∀ Y ∈ 𝒴, ∀ Z ∈ 𝒴, RLe Y Z ∨ RLe Z Y ∨ Disjoint Y.1 Z.1

/-- The size `|I| + |O|` of a biset. -/
def rs (Y : Finset V × Finset V) : ℕ := Y.1.card + Y.2.card

theorem rs_le (Y : Finset V × Finset V) : rs Y ≤ 2 * Fintype.card V := by
  have := card_le_univ Y.1
  have := card_le_univ Y.2
  unfold rs
  omega

theorem rs_union_lt {Y Z : Finset V × Finset V} (h : ¬ RLe Z Y) : rs Y < rs (Y.1 ∪ Z.1, Y.2 ∪ Z.2) := by
  have h1 : Y.1.card ≤ (Y.1 ∪ Z.1).card := card_le_card subset_union_left
  have h2 : Y.2.card ≤ (Y.2 ∪ Z.2).card := card_le_card subset_union_left
  unfold rs
  dsimp only
  by_contra hh
  refine h ⟨?_, ?_⟩
  · rw [eq_of_subset_of_card_le (subset_union_left (s₁ := Y.1) (s₂ := Z.1)) (by omega)]
    exact subset_union_right
  · rw [eq_of_subset_of_card_le (subset_union_left (s₁ := Y.2) (s₂ := Z.2)) (by omega)]
    exact subset_union_right

/-- The potential of a biset: positive, and strictly smaller in total after uncrossing. -/
def rpot (Y : Finset V × Finset V) : ℕ := (2 * Fintype.card V) ^ 2 + 1 - rs Y ^ 2

theorem rpot_eq (Y : Finset V × Finset V) : rpot Y + rs Y ^ 2 = (2 * Fintype.card V) ^ 2 + 1 := by
  have := Nat.pow_le_pow_left (rs_le Y) 2
  unfold rpot
  omega

theorem rpot_lt {Y Z : Finset V × Finset V} (h : ¬ RLe Y Z) (h' : ¬ RLe Z Y) :
    rpot (Y.1 ∩ Z.1, Y.2 ∩ Z.2) + rpot (Y.1 ∪ Z.1, Y.2 ∪ Z.2) < rpot Y + rpot Z := by
  have a1 := rpot_eq Y
  have a2 := rpot_eq Z
  have a3 := rpot_eq (Y.1 ∩ Z.1, Y.2 ∩ Z.2)
  have a4 := rpot_eq (Y.1 ∪ Z.1, Y.2 ∪ Z.2)
  have b1 := rs_union_lt h'
  have b2 := rs_union_lt h
  rw [union_comm Z.1, union_comm Z.2] at b2
  have b3 : rs (Y.1 ∩ Z.1, Y.2 ∩ Z.2) + rs (Y.1 ∪ Z.1, Y.2 ∪ Z.2) = rs Y + rs Z := by
    have := card_union_add_card_inter Y.1 Z.1
    have := card_union_add_card_inter Y.2 Z.2
    unfold rs
    dsimp only
    omega
  generalize rs (Y.1 ∩ Z.1, Y.2 ∩ Z.2) = p at *
  generalize rs (Y.1 ∪ Z.1, Y.2 ∪ Z.2) = q at *
  have : rs Y ^ 2 + rs Z ^ 2 < p ^ 2 + q ^ 2 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt b1
    have hz : rs Z = p + (k + 1) := by omega
    rw [hz] at b2 ⊢
    subst hk
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_lt b2
    have : rs Y = p + l + 1 := by omega
    rw [this]
    nlinarith
  omega

open Classical in
/-- Every set of edges, each entering a good biset, is covered by a laminar family of good bisets. -/
theorem r_laminar (hH : CC c H A) (hD0A : D0 ⊆ A) (hD0 : 2 * c + 1 ≤ D0.card) (E : Finset (V × V))
    (hE : ∀ e ∈ E, ∃ Y, RGood c H A D0 𝒰 Y ∧ e ∈ lkE H A Y.1 Y.2) :
    ∃ 𝒴 : Finset (Finset V × Finset V), RLam 𝒴 ∧ (∀ Y ∈ 𝒴, RGood c H A D0 𝒰 Y) ∧ ∀ e ∈ E, ∃ Y ∈ 𝒴, e ∈ lkE H A Y.1 Y.2 := by
  obtain ⟨𝒴, h𝒴, hmin⟩ := exists_min_image
    (univ.filter fun 𝒴 : Finset (Finset V × Finset V) =>
      (∀ Y ∈ 𝒴, RGood c H A D0 𝒰 Y) ∧ ∀ e ∈ E, ∃ Y ∈ 𝒴, e ∈ lkE H A Y.1 Y.2) (fun 𝒴 => ∑ Y ∈ 𝒴, rpot Y)
    ⟨univ.filter fun Y => RGood c H A D0 𝒰 Y, mem_filter.2 ⟨mem_univ _, fun Y hY => (mem_filter.1 hY).2, fun e he => by
      obtain ⟨Y, h1, h2⟩ := hE e he
      exact ⟨Y, mem_filter.2 ⟨mem_univ _, h1⟩, h2⟩⟩⟩
  obtain ⟨-, hg, hcov⟩ := mem_filter.1 h𝒴
  refine ⟨𝒴, fun Y hY Z hZ => ?_, hg, hcov⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2, n3⟩ := hcon
  rw [not_disjoint_iff_nonempty_inter] at n3
  obtain ⟨k1, k2, k3⟩ := r_uncross hH hD0A hD0 (hg Y hY) (hg Z hZ) n3
  have hYZ : Y ≠ Z := by
    rintro rfl
    exact n1 ⟨Subset.rfl, Subset.rfl⟩
  have hZ' : Z ∈ 𝒴.erase Y := mem_erase.2 ⟨hYZ.symm, hZ⟩
  set P : Finset V × Finset V := (Y.1 ∩ Z.1, Y.2 ∩ Z.2) with hP
  set Q : Finset V × Finset V := (Y.1 ∪ Z.1, Y.2 ∪ Z.2) with hQ
  have hle := hmin (insert P (insert Q ((𝒴.erase Y).erase Z))) (mem_filter.2 ⟨mem_univ _, ?_, ?_⟩)
  · have hpl := rpot_lt n1 n2
    have e1 := add_sum_erase 𝒴 rpot hY
    have e2 := add_sum_erase (𝒴.erase Y) rpot hZ'
    have ins : ∀ (S : Finset (Finset V × Finset V)) R, ∑ W ∈ insert R S, rpot W ≤ rpot R + ∑ W ∈ S, rpot W := by
      intro S R
      by_cases hR : R ∈ S
      · rw [insert_eq_of_mem hR]; omega
      · rw [sum_insert hR]
    have e3 := ins (insert Q ((𝒴.erase Y).erase Z)) P
    have e4 := ins ((𝒴.erase Y).erase Z) Q
    rw [← hP, ← hQ] at hpl
    omega
  · intro W hW
    simp only [mem_insert, mem_erase] at hW
    rcases hW with rfl | rfl | hW
    · exact k1
    · exact k2
    · exact hg W hW.2.2
  · intro e he
    obtain ⟨W, hW, heW⟩ := hcov e he
    have hq : e ∈ lkE H A Y.1 Y.2 ∨ e ∈ lkE H A Z.1 Z.2 →
        ∃ W ∈ insert P (insert Q ((𝒴.erase Y).erase Z)), e ∈ lkE H A W.1 W.2 := by
      intro hh
      rcases k3 e hh with h | h
      · exact ⟨P, by simp, h⟩
      · exact ⟨Q, by simp, h⟩
    by_cases h1 : W = Y
    · exact hq (Or.inl (h1 ▸ heW))
    by_cases h2 : W = Z
    · exact hq (Or.inr (h2 ▸ heW))
    exact ⟨W, by simp [h1, h2, hW], heW⟩

/-- Union of the interiors. -/
def rJ (𝒴 : Finset (Finset V × Finset V)) : Finset V := 𝒴.biUnion Prod.fst

/-- Units meeting `J`. -/
def rU (𝒰 : Finset (Finset V)) (J : Finset V) : Finset (Finset V) := 𝒰.filter fun D => ¬ Disjoint D J

theorem rU_sub (𝒰 : Finset (Finset V)) (J : Finset V) : rU 𝒰 J ⊆ 𝒰 := filter_subset _ _

/-- Edges entering a member. -/
noncomputable def rcov (H : SimpleGraph V) (A : Finset V) (𝒴 : Finset (Finset V × Finset V)) : Finset (V × V) :=
  𝒴.biUnion fun Y => lkE H A Y.1 Y.2

/-- **Main count.** For a laminar family with union `J` of the interiors, the number of edges entering a member is at most
`|J| + ∑ (c - |D|)` over the units `D` meeting `J`. -/
theorem r_count (hH : CC c H A) (hD0A : D0 ⊆ A) (hD0 : 2 * c + 1 ≤ D0.card)
    (hsz : ∀ D ∈ 𝒰, D.card ≤ 1 ∨ 2 * c + 1 ≤ D.card) (hcovA : ∀ x ∈ A, ∃ D ∈ 𝒰, x ∈ D)
    (hT : ∀ S ⊆ 𝒰, S.Nonempty → ((∑ D ∈ S, (D.card : ℤ)) + c - 1 ≤ (S.biUnion id).card + (c - 1) * S.card)) :
    ∀ n : ℕ, ∀ 𝒴 : Finset (Finset V × Finset V), 𝒴.card = n → RLam 𝒴 → (∀ Y ∈ 𝒴, RGood c H A D0 𝒰 Y) →
      ((rcov H A 𝒴).card : ℤ) + ∑ D ∈ rU 𝒰 (rJ 𝒴), ((D.card : ℤ) - c) ≤ (rJ 𝒴).card := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro 𝒴 hn hlam hg
  rcases 𝒴.eq_empty_or_nonempty with rfl | hne
  · simp [rcov, rU, rJ]
  obtain ⟨Y, hY, hmax⟩ := exists_max_image 𝒴 rs hne
  have hYg := hg Y hY
  -- members are nested in `Y` or have interior disjoint from that of `Y`
  have hdich : ∀ Z ∈ 𝒴, ¬ RLe Z Y → Disjoint Y.1 Z.1 := by
    intro Z hZ hZY
    rcases hlam Y hY Z hZ with h | h | h
    · exfalso
      have h1 := card_le_card h.1
      have h2 := card_le_card h.2
      have h3 := hmax Z hZ
      unfold rs at h3
      exact hZY ⟨(eq_of_subset_of_card_le h.1 (by omega)).ge, (eq_of_subset_of_card_le h.2 (by omega)).ge⟩
    · exact absurd h hZY
    · exact h
  by_cases h2 : ∃ Z ∈ 𝒴, ¬ RLe Z Y
  · -- split off the members not nested in `Y`
    obtain ⟨Z0, hZ0, hZ0Y⟩ := h2
    set 𝒴1 := 𝒴.filter fun Z => RLe Z Y with h𝒴1
    set 𝒴2 := 𝒴.filter fun Z => ¬ RLe Z Y with h𝒴2
    have hcard : 𝒴1.card + 𝒴2.card = 𝒴.card := card_filter_add_card_filter_not _
    have p1 : 0 < 𝒴1.card := card_pos.2 ⟨Y, mem_filter.2 ⟨hY, Subset.rfl, Subset.rfl⟩⟩
    have p2 : 0 < 𝒴2.card := card_pos.2 ⟨Z0, mem_filter.2 ⟨hZ0, hZ0Y⟩⟩
    have i1 := ih 𝒴1.card (by omega) 𝒴1 rfl (fun Z hZ W hW => hlam Z (mem_filter.1 hZ).1 W (mem_filter.1 hW).1)
      (fun Z hZ => hg Z (mem_filter.1 hZ).1)
    have i2 := ih 𝒴2.card (by omega) 𝒴2 rfl (fun Z hZ W hW => hlam Z (mem_filter.1 hZ).1 W (mem_filter.1 hW).1)
      (fun Z hZ => hg Z (mem_filter.1 hZ).1)
    have hU : 𝒴 = 𝒴1 ∪ 𝒴2 := (filter_union_filter_not_eq _ _).symm
    have hJ : rJ 𝒴 = rJ 𝒴1 ∪ rJ 𝒴2 := by
      conv_lhs => rw [hU]
      exact union_biUnion
    have hC : rcov H A 𝒴 = rcov H A 𝒴1 ∪ rcov H A 𝒴2 := by
      conv_lhs => rw [hU]
      exact union_biUnion
    have hJ1 : rJ 𝒴1 ⊆ Y.1 := biUnion_subset.2 fun Z hZ => (mem_filter.1 hZ).2.1
    have hJd : Disjoint (rJ 𝒴1) (rJ 𝒴2) := by
      refine Disjoint.mono_left hJ1 ((disjoint_biUnion_right _ _ _).2 fun Z hZ => ?_)
      exact hdich Z (mem_filter.1 hZ).1 (mem_filter.1 hZ).2
    have hUu : rU 𝒰 (rJ 𝒴) = rU 𝒰 (rJ 𝒴1) ∪ rU 𝒰 (rJ 𝒴2) := by
      ext D
      simp only [rU, mem_filter, mem_union, hJ, disjoint_union_right]
      tauto
    have hUd : Disjoint (rU 𝒰 (rJ 𝒴1)) (rU 𝒰 (rJ 𝒴2)) := by
      refine disjoint_left.2 fun D hD hD' => ?_
      obtain ⟨hDU, hD1⟩ := mem_filter.1 hD
      obtain ⟨-, hD2⟩ := mem_filter.1 hD'
      obtain ⟨x, hx, hx1⟩ := not_disjoint_iff.1 hD1
      obtain ⟨y, hy, hy1⟩ := not_disjoint_iff.1 hD2
      obtain ⟨Z, hZ, hyZ⟩ := mem_biUnion.1 hy1
      obtain ⟨hZ, hZY⟩ := mem_filter.1 hZ
      have hd := hdich Z hZ hZY
      have hxY := hJ1 hx1
      rcases hsz D hDU with h | h
      · have := card_le_one.1 h x hx y hy
        subst this
        exact disjoint_left.1 hd hxY hyZ
      · have q1 := (hYg.unit D hDU).resolve_right fun h => disjoint_left.1 h hx hxY
        have q2 := ((hg Z hZ).unit D hDU).resolve_right fun h => disjoint_left.1 h hy hyZ
        refine r_two_walls hYg (hg Z hZ) h fun z hz => ?_
        have := q1 hz
        have := q2 hz
        have := fun h : z ∈ Y.1 => disjoint_left.1 hd h
        simp only [mem_sdiff]
        tauto
    have c1 := card_union_le (rcov H A 𝒴1) (rcov H A 𝒴2)
    rw [hUu, sum_union hUd, hC, hJ, card_union_of_disjoint hJd]
    push_cast
    have c1' : ((rcov H A 𝒴1 ∪ rcov H A 𝒴2).card : ℤ) ≤ (rcov H A 𝒴1).card + (rcov H A 𝒴2).card := by exact_mod_cast c1
    linarith
  · -- everything is nested in `Y`
    push Not at h2
    set 𝒴1 := 𝒴.erase Y with h𝒴1
    have hcard : 𝒴1.card = 𝒴.card - 1 := card_erase_of_mem hY
    have hpos := hne.card_pos
    have i1 := ih 𝒴1.card (by omega) 𝒴1 rfl (fun Z hZ W hW => hlam Z (mem_of_mem_erase hZ) W (mem_of_mem_erase hW))
      (fun Z hZ => hg Z (mem_of_mem_erase hZ))
    set J := rJ 𝒴1 with hJdef
    have hJ1 : J ⊆ Y.1 := biUnion_subset.2 fun Z hZ => (h2 Z (mem_of_mem_erase hZ)).1
    have hJY : rJ 𝒴 = Y.1 := by
      refine Subset.antisymm (biUnion_subset.2 fun Z hZ => (h2 Z hZ).1) (subset_biUnion_of_mem Prod.fst hY)
    -- new edges
    have hsplit : (lkE H A J Y.2).card + ((lkE H A Y.1 Y.2).filter fun e => e.1 ∉ J).card = (lkE H A Y.1 Y.2).card := by
      rw [← card_filter_add_card_filter_not (s := lkE H A Y.1 Y.2) (fun e => e.1 ∈ J)]
      congr 2
      ext ⟨a, b⟩
      rw [mem_filter, lk_mem_E, lk_mem_E]
      have := @hJ1 a
      tauto
    have hcov : (rcov H A 𝒴).card ≤ (rcov H A 𝒴1).card + ((lkE H A Y.1 Y.2).filter fun e => e.1 ∉ J).card := by
      refine (card_le_card ?_).trans (card_union_le _ _)
      rintro ⟨a, b⟩ he
      obtain ⟨Z, hZ, heZ⟩ := mem_biUnion.1 he
      by_cases hZY : Z = Y
      · subst hZY
        by_cases ha : a ∈ J
        · obtain ⟨W, hW, haW⟩ := mem_biUnion.1 ha
          obtain ⟨-, h4, h5⟩ := lk_mem_E.1 heZ
          exact mem_union_left _ (mem_biUnion.2 ⟨W, hW,
            lk_mem_E.2 ⟨haW, ⟨h4.1, fun h => h4.2 ((h2 W (mem_of_mem_erase hW)).2 h)⟩, h5⟩⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨heZ, ha⟩)
      · exact mem_union_left _ (mem_biUnion.2 ⟨Z, mem_erase.2 ⟨hZY, hZ⟩, heZ⟩)
    have hUsub : rU 𝒰 J ⊆ rU 𝒰 Y.1 := by
      intro D hD
      obtain ⟨h1, h3⟩ := mem_filter.1 hD
      exact mem_filter.2 ⟨h1, fun h => h3 (h.mono_right hJ1)⟩
    have hsum := sum_sdiff hUsub (f := fun D : Finset V => (D.card : ℤ) - c)
    have hgY := hYg.g
    unfold lkg at hgY
    have w1 := card_sdiff_of_subset hYg.sub
    have w2 := card_sdiff_of_subset (hJ1.trans hYg.sub)
    have w3 := card_le_card hYg.sub
    have w4 := card_le_card hJ1
    rw [hJY]
    suffices hs : (((lkE H A Y.1 Y.2).filter fun e => e.1 ∉ J).card : ℤ) +
        ∑ D ∈ rU 𝒰 Y.1 \ rU 𝒰 J, ((D.card : ℤ) - c) ≤ Y.1.card - J.card by
      have hcov' : ((rcov H A 𝒴).card : ℤ) ≤ (rcov H A 𝒴1).card + ((lkE H A Y.1 Y.2).filter fun e => e.1 ∉ J).card := by
        exact_mod_cast hcov
      linarith
    rcases (rU 𝒰 Y.1 \ rU 𝒰 J).eq_empty_or_nonempty with h0 | h0
    · rw [h0, sum_empty, add_zero]
      have hJne : J.Nonempty := by
        obtain ⟨x, hx⟩ := hYg.ne
        obtain ⟨D, hD, hxD⟩ := hcovA x (hYg.subA (hYg.sub hx))
        have h3 : D ∈ rU 𝒰 J := sdiff_eq_empty_iff_subset.1 h0 (mem_filter.2 ⟨hD, not_disjoint_iff.2 ⟨x, hxD, hx⟩⟩)
        obtain ⟨y, -, hy⟩ := not_disjoint_iff.1 (mem_filter.1 h3).2
        exact ⟨y, hy⟩
      have hout : (A \ Y.2).Nonempty := by
        by_contra hh
        rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hh
        refine r_two_walls hYg hYg hD0 fun x hx => Or.inl (mem_sdiff.2 ⟨hh (hD0A hx), disjoint_left.1 hYg.dis hx⟩)
      have := lk_le_g hH hJne (hJ1.trans hYg.sub) hYg.subA hout
      unfold lkg at this
      omega
    · have t := hT _ (sdiff_subset.trans (rU_sub _ _)) h0
      have hB : (rU 𝒰 Y.1 \ rU 𝒰 J).biUnion id ⊆ Y.2 \ J := by
        refine biUnion_subset.2 fun D hD x hx => ?_
        obtain ⟨hD1, hD2⟩ := mem_sdiff.1 hD
        obtain ⟨hDU, hD1⟩ := mem_filter.1 hD1
        exact mem_sdiff.2 ⟨(hYg.unit D hDU).resolve_right hD1 hx,
          fun hxJ => hD2 (mem_filter.2 ⟨hDU, not_disjoint_iff.2 ⟨x, hx, hxJ⟩⟩)⟩
      have hB' := card_le_card hB
      have hp := h0.card_pos
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
      have key : ((c : ℤ) - 1) * (rU 𝒰 Y.1 \ rU 𝒰 J).card = (rU 𝒰 Y.1 \ rU 𝒰 J).card * c - (rU 𝒰 Y.1 \ rU 𝒰 J).card := by ring
      rw [key] at t
      omega

/-- A small separation crossed by a single edge gives a good biset. -/
theorem r_good_of_sep {S T : Finset V} (hc : 1 ≤ c) (hST : S ∪ T = A) (hcard : (S ∩ T).card ≤ c - 1) {u v : V} (hu : u ∈ S \ T)
    (hv : v ∈ T \ S) (hadj : H.Adj u v) (honly : ∀ a ∈ S \ T, ∀ b ∈ T \ S, H.Adj a b → a = u ∧ b = v)
    (hunit : ∀ D ∈ 𝒰, D ⊆ S ∨ D ⊆ T) (hD0 : D0 ⊆ T) :
    ∃ Y, RGood c H A D0 𝒰 Y ∧ (u, v) ∈ lkE H A Y.1 Y.2 := by
  have hv' := mem_sdiff.1 hv
  refine ⟨(S \ T, S), ⟨sdiff_subset, hST ▸ subset_union_left, ⟨u, hu⟩,
    disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx').2 (hD0 hx), ?_, fun D hD => (hunit D hD).imp_right fun h =>
      disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx').2 (h hx)⟩,
    lk_mem_E.2 ⟨hu, ⟨hST ▸ mem_union_right _ hv'.1, hv'.2⟩, hadj⟩⟩
  have h1 : (lkE H A (S \ T) S).card ≤ 1 := by
    refine (card_le_card (t := {(u, v)}) ?_).trans (card_singleton _).le
    rintro ⟨a, b⟩ hab
    obtain ⟨h1, h2, h3⟩ := lk_mem_E.1 hab
    have hb : b ∈ T \ S := by
      rw [← hST, mem_union] at h2
      exact mem_sdiff.2 ⟨h2.1.resolve_left h2.2, h2.2⟩
    obtain ⟨rfl, rfl⟩ := honly a h1 b hb h3
    exact mem_singleton_self _
  unfold lkg
  dsimp only
  rw [sdiff_sdiff_right_self]
  have : (S ⊓ T).card = (S ∩ T).card := rfl
  omega

open Classical in
/-- **Lemma R.** `H` is `c`-connected on `A`; the units `D ∈ 𝓓` (at least one) are subsets of `A` with at least `2c+1` vertices and any
subfamily overlaps in total by at most `(c-1)(u-1)`; every edge `uv` of `M ≤ H` inside `A` has a separation `(S,T)` of `H - uv` on `A` of order at most `c-1`
with `u ∈ S \ T`, `v ∈ T \ S` that splits no unit. With `s` the number of vertices of `A` in no unit and `ov = ∑|D| + s - |A|`,
`M` has at most `c (|𝓓| - 1 + s) - ov` edges inside `A` (`opairs` counts every edge twice). -/
theorem lemmaR (hc : 2 ≤ c) {H M : SimpleGraph V} {A : Finset V} (hH : CC c H A) (𝓓 : Finset (Finset V)) (hne : 𝓓.Nonempty)
    (h𝓓 : ∀ D ∈ 𝓓, D ⊆ A ∧ 2 * c + 1 ≤ D.card)
    (hT : ∀ S ⊆ 𝓓, S.Nonempty → ∑ D ∈ S, D.card + (c - 1) ≤ (S.biUnion id).card + (c - 1) * S.card)
    (hM : M ≤ H)
    (hcrit : ∀ u ∈ A, ∀ v ∈ A, M.Adj u v → ∃ S T : Finset V, S ∪ T = A ∧ (S ∩ T).card ≤ c - 1 ∧ u ∈ S \ T ∧ v ∈ T \ S ∧
      (∀ a ∈ S \ T, ∀ b ∈ T \ S, H.Adj a b → a = u ∧ b = v) ∧ ∀ D ∈ 𝓓, D ⊆ S ∨ D ⊆ T) :
    ((opairs M A).card : ℤ) + 2 * (∑ D ∈ 𝓓, (D.card : ℤ) + (loose 𝓓 A).card - A.card) + 2 * c ≤
      2 * c * (𝓓.card + (loose 𝓓 A).card) := by
  obtain ⟨D0, hD0⟩ := hne
  obtain ⟨hD0A, hD0c⟩ := h𝓓 D0 hD0
  set f : V → Finset V := fun x => {x} with hf
  have hfinj : Function.Injective f := fun x y h => singleton_injective h
  set 𝒰 := 𝓓 ∪ (loose 𝓓 A).image f with h𝒰
  have hdisU : ∀ L ⊆ loose 𝓓 A, ∀ S ⊆ 𝓓, Disjoint S (L.image f) := by
    intro L hL S hS
    refine disjoint_left.2 fun D hD hD' => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hD'
    exact (mem_filter.1 (hL hx)).2 _ (hS hD) (mem_singleton_self x)
  have hsumL : ∀ L ⊆ loose 𝓓 A, ∀ S ⊆ 𝓓, ∑ D ∈ S ∪ L.image f, (D.card : ℤ) = ∑ D ∈ S, (D.card : ℤ) + L.card := by
    intro L hL S hS
    rw [sum_union (hdisU L hL S hS), sum_image fun x _ y _ h => hfinj h]
    simp [hf]
  have hcardL : ∀ L ⊆ loose 𝓓 A, ∀ S ⊆ 𝓓, (S ∪ L.image f).card = S.card + L.card := by
    intro L hL S hS
    rw [card_union_of_disjoint (hdisU L hL S hS), card_image_of_injective _ hfinj]
  have hT' : ∀ S ⊆ 𝒰, S.Nonempty → ((∑ D ∈ S, (D.card : ℤ)) + c - 1 ≤ (S.biUnion id).card + (c - 1) * S.card) := by
    intro S hS hSne
    set S1 := S.filter fun D => D ∈ 𝓓 with hS1
    set L := (loose 𝓓 A).filter fun x => f x ∈ S with hL
    have hS1' : S1 ⊆ 𝓓 := fun D hD => (mem_filter.1 hD).2
    have hL' : L ⊆ loose 𝓓 A := filter_subset _ _
    have hSe : S = S1 ∪ L.image f := by
      ext D
      rw [mem_union, mem_image]
      constructor
      · intro hD
        rcases mem_union.1 (hS hD) with h | h
        · exact Or.inl (mem_filter.2 ⟨hD, h⟩)
        · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
          exact Or.inr ⟨x, mem_filter.2 ⟨hx, hD⟩, rfl⟩
      · rintro (h | ⟨x, hx, rfl⟩)
        · exact (mem_filter.1 h).1
        · exact (mem_filter.1 hx).2
    have hb : (S1.biUnion id).card + L.card ≤ (S.biUnion id).card := by
      rw [← card_union_of_disjoint]
      · refine card_le_card (union_subset (biUnion_subset_biUnion_of_subset_left _ (filter_subset _ _)) fun x hx => ?_)
        exact mem_biUnion.2 ⟨f x, (mem_filter.1 hx).2, mem_singleton_self x⟩
      · refine disjoint_left.2 fun x hx hx' => ?_
        obtain ⟨D, hD, hxD⟩ := mem_biUnion.1 hx
        exact (mem_filter.1 (hL' hx')).2 D (hS1' hD) hxD
    have hcS := hcardL L hL' S1 hS1'
    have hsS := hsumL L hL' S1 hS1'
    rw [← hSe] at hcS hsS
    have hcc : (1 : ℤ) ≤ (c : ℤ) - 1 := by omega
    have hbz : ((S1.biUnion id).card : ℤ) + L.card ≤ (S.biUnion id).card := by exact_mod_cast hb
    rw [hsS, hcS]
    push_cast
    have hLn : (0 : ℤ) ≤ L.card := Int.natCast_nonneg _
    rcases S1.eq_empty_or_nonempty with h0 | h0
    · have hp := hSne.card_pos
      rw [hcS, h0, card_empty] at hp
      have hp' : (1 : ℤ) ≤ L.card := by omega
      rw [h0] at hbz ⊢
      simp only [sum_empty, card_empty, biUnion_empty] at hbz ⊢
      push_cast at hbz ⊢
      nlinarith
    · have t := hT S1 hS1' h0
      have t' : (∑ D ∈ S1, (D.card : ℤ)) + (c - 1) ≤ (S1.biUnion id).card + (c - 1) * S1.card := by
        have : ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 := by omega
        rw [← this]
        exact_mod_cast t
      nlinarith
  have hsz : ∀ D ∈ 𝒰, D.card ≤ 1 ∨ 2 * c + 1 ≤ D.card := by
    intro D hD
    rcases mem_union.1 hD with h | h
    · exact Or.inr (h𝓓 D h).2
    · obtain ⟨x, -, rfl⟩ := mem_image.1 h
      exact Or.inl (card_singleton x).le
  have hcovA : ∀ x ∈ A, ∃ D ∈ 𝒰, x ∈ D := by
    intro x hx
    by_cases h : ∃ D ∈ 𝓓, x ∈ D
    · obtain ⟨D, hD, hxD⟩ := h
      exact ⟨D, mem_union_left _ hD, hxD⟩
    · push Not at h
      exact ⟨f x, mem_union_right _ (mem_image_of_mem f (mem_filter.2 ⟨hx, h⟩)), mem_singleton_self x⟩
  -- directed edges entering a good biset
  set E := (opairs M A).filter fun e => ∃ Y, RGood c H A D0 𝒰 Y ∧ e ∈ lkE H A Y.1 Y.2 with hE
  have hSO : opairs M A ⊆ E ∪ E.image Prod.swap := by
    rintro ⟨u, v⟩ he
    obtain ⟨hu, hv, huv⟩ := r_mem_opairs.1 he
    obtain ⟨S, T, hST, hcard, huS, hvT, honly, hun⟩ := hcrit u hu v hv huv
    have hun' : ∀ D ∈ 𝒰, D ⊆ S ∨ D ⊆ T := by
      intro D hD
      rcases mem_union.1 hD with h | h
      · exact hun D h
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
        have := (mem_filter.1 hx).1
        rw [← hST, mem_union] at this
        exact this.imp singleton_subset_iff.2 singleton_subset_iff.2
    rcases hun D0 hD0 with h | h
    · refine mem_union_right _ (mem_image.2 ⟨(v, u), mem_filter.2 ⟨r_mem_opairs.2 ⟨hv, hu, huv.symm⟩, ?_⟩, rfl⟩)
      exact r_good_of_sep (S := T) (T := S) (by omega) (by rw [union_comm]; exact hST) (by rw [inter_comm]; exact hcard) hvT huS
        (hM huv).symm (fun a ha b hb hab => (honly b hb a ha hab.symm).symm) (fun D hD => (hun' D hD).symm) h
    · exact mem_union_left _ (mem_filter.2 ⟨he, r_good_of_sep (by omega) hST hcard huS hvT (hM huv) honly hun' h⟩)
  have hS2 : (opairs M A).card ≤ 2 * E.card := by
    have h1 := card_le_card hSO
    have h2 := card_union_le E (E.image Prod.swap)
    have h3 : (E.image Prod.swap).card ≤ E.card := card_image_le
    omega
  obtain ⟨𝒴, hlam, hg, hcov⟩ := r_laminar hH hD0A hD0c E fun e he => (mem_filter.1 he).2
  have hmain := r_count hH hD0A hD0c hsz hcovA hT' _ 𝒴 rfl hlam hg
  have hEc : E.card ≤ (rcov H A 𝒴).card := card_le_card fun e he => mem_biUnion.2 (hcov e he)
  -- the units avoiding all interiors, among them `D0`
  have hJA : rJ 𝒴 ⊆ A := biUnion_subset.2 fun Y hY => (hg Y hY).sub.trans (hg Y hY).subA
  have h0 : (𝒰 \ rU 𝒰 (rJ 𝒴)).Nonempty := by
    refine ⟨D0, mem_sdiff.2 ⟨mem_union_left _ hD0, fun h => (mem_filter.1 h).2 ?_⟩⟩
    exact (disjoint_biUnion_right _ _ _).2 fun Y hY => (hg Y hY).dis
  have t := hT' _ sdiff_subset h0
  have hB : (𝒰 \ rU 𝒰 (rJ 𝒴)).biUnion id ⊆ A \ rJ 𝒴 := by
    refine biUnion_subset.2 fun D hD x hx => ?_
    obtain ⟨hDU, hD2⟩ := mem_sdiff.1 hD
    refine mem_sdiff.2 ⟨?_, fun hxJ => hD2 (mem_filter.2 ⟨hDU, not_disjoint_iff.2 ⟨x, hx, hxJ⟩⟩)⟩
    rcases mem_union.1 hDU with h | h
    · exact (h𝓓 D h).1 hx
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
      rw [mem_singleton.1 hx]
      exact (mem_filter.1 hy).1
  have hB' := card_le_card hB
  rw [card_sdiff_of_subset hJA] at hB'
  have hJc := card_le_card hJA
  have hp := h0.card_pos
  have hsum := sum_sdiff (rU_sub 𝒰 (rJ 𝒴)) (f := fun D : Finset V => (D.card : ℤ) - c)
  rw [sum_sub_distrib (s := 𝒰 \ rU 𝒰 (rJ 𝒴)), sum_sub_distrib (s := 𝒰), sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    hsumL _ Subset.rfl 𝓓 Subset.rfl, hcardL _ Subset.rfl 𝓓 Subset.rfl] at hsum
  push_cast at hsum
  have k1 : ((c : ℤ) - 1) * (𝒰 \ rU 𝒰 (rJ 𝒴)).card = (𝒰 \ rU 𝒰 (rJ 𝒴)).card * c - (𝒰 \ rU 𝒰 (rJ 𝒴)).card := by ring
  rw [k1] at t
  have k2 : 2 * (c : ℤ) * (𝓓.card + (loose 𝓓 A).card) = 2 * ((𝓓.card + (loose 𝓓 A).card) * c) := by ring
  rw [k2]
  omega

end AllN

