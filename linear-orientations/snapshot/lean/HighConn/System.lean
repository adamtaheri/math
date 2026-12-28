import HighConn.Basic

/-! # The optimal system and its exchange properties -/

open Finset Packing

namespace HighConn

variable {V : Type*} [Fintype V] [DecidableEq V] {c M m N : ℕ} {G : SimpleGraph V} {χ : Sym2 V → Fin (m + N + 1)}

/-! ### Helper lemmas -/

theorem sys_mem_Eo {R : SimpleGraph V} {K : Finset (Finset V)} {e : V × V} :
    e ∈ Eo R K ↔ R.Adj e.1 e.2 ∧ ¬ ∃ D ∈ K, e.1 ∈ D ∧ e.2 ∈ D := by
  classical
  simp [Eo]

theorem sys_cc_mono {R R' : SimpleGraph V} (h : R ≤ R') : ∀ U ∈ members c M R, CC c R' U :=
  fun _ hU => (mem_members.1 hU).2.1.mono h

/-- Adding an edge that lies in no common member makes the key larger. -/
theorem sys_keyLT {R R' : SimpleGraph V} (h : R ≤ R') {u v : V} (h1 : ¬ R.Adj u v) (h2 : R'.Adj u v)
    (hout : ¬ ∃ U ∈ members c M R, u ∈ U ∧ v ∈ U) : KeyLT c M R R' := by
  rcases (cover_mono (sys_cc_mono (c := c) (M := M) h)).lt_or_eq with hlt | he
  · exact Or.inl hlt
  · refine Or.inr ⟨he, ?_⟩
    have hm := members_eq_of_cover (sys_cc_mono h) he
    unfold outside
    rw [hm]
    refine card_lt_card ((ssubset_iff_of_subset fun e hf => ?_).2 ⟨(u, v), sys_mem_Eo.2 ⟨h2, hout⟩, fun hf => h1 (sys_mem_Eo.1 hf).1⟩)
    rw [sys_mem_Eo] at hf ⊢
    exact ⟨h hf.1, hf.2⟩

omit [Fintype V] [DecidableEq V] in
theorem sys_col_congr {χ χ' : Sym2 V → Fin (m + N + 1)} {j : ℕ} (h : ∀ z, (χ' z : ℕ) = j ↔ (χ z : ℕ) = j) :
    col G χ' j = col G χ j := by
  ext u v
  show (_ ∧ _) ↔ (_ ∧ _)
  rw [h]

theorem sys_keyEQ_refl (R : SimpleGraph V) : KeyEQ c M R R := ⟨rfl, rfl⟩

theorem exists_bestSys (h : ∃ χ : Sym2 V → Fin (m + N + 1), GoodSys c m N G χ) : ∃ χ : Sym2 V → Fin (m + N + 1), BestSys c M m N G χ := by
  classical
  obtain ⟨χ₀, h₀⟩ := h
  have : Nonempty {χ : Sym2 V → Fin (m + N + 1) // GoodSys c m N G χ} := ⟨⟨χ₀, h₀⟩⟩
  let f : {χ : Sym2 V → Fin (m + N + 1) // GoodSys c m N G χ} → Lex (ℕ → ℕ ×ₗ ℕ) := fun χ =>
    toLex fun i => toLex (cover c M (col G χ.1 (m + i)), outside c M (col G χ.1 (m + i)))
  obtain ⟨⟨χ, hg⟩, hχ⟩ := Finite.exists_max f
  refine ⟨χ, hg, fun χ' hg' s _ heq hlt => ?_⟩
  refine absurd (hχ ⟨χ', hg'⟩) (not_le.2 ?_)
  refine ⟨s, fun i hi => ?_, ?_⟩
  · show toLex (cover c M (col G χ (m + i)), outside c M (col G χ (m + i))) =
      toLex (cover c M (col G χ' (m + i)), outside c M (col G χ' (m + i)))
    rw [(heq i hi).1, (heq i hi).2]
  · show toLex (cover c M (col G χ (m + s)), outside c M (col G χ (m + s))) <
      toLex (cover c M (col G χ' (m + s)), outside c M (col G χ' (m + s)))
    rw [Prod.Lex.toLex_lt_toLex]
    exact hlt

/-- `m` edge-disjoint `c`-connected spanning subgraphs give a good system. -/
theorem exists_goodSys (hc : 1 ≤ c) (H : Fin m → SimpleGraph V) (h : ∀ i, H i ≤ G ∧ IsKConnected (H i) c)
    (hd : ∀ i j, i ≠ j → Disjoint (H i) (H j)) : ∃ χ : Sym2 V → Fin (m + N + 1), GoodSys c m N G χ := by
  classical
  let χ : Sym2 V → Fin (m + N + 1) := fun z =>
    if hz : ∃ i, z ∈ (H i).edgeSet then ⟨hz.choose, by omega⟩ else ⟨m, by omega⟩
  refine ⟨χ, fun j hj => ((cc_univ_iff hc _).2 (h ⟨j, hj⟩).2).mono fun u v huv => ?_⟩
  refine ⟨(h _).1 huv, ?_⟩
  have hz : ∃ i, s(u, v) ∈ (H i).edgeSet := ⟨⟨j, hj⟩, huv⟩
  have hi : hz.choose = ⟨j, hj⟩ := by
    by_contra hne
    exact (SimpleGraph.disjoint_left.1 (hd _ _ hne)) u v hz.choose_spec huv
  show ((if hz : ∃ i, s(u, v) ∈ (H i).edgeSet then ⟨hz.choose, by omega⟩ else ⟨m, by omega⟩ : Fin (m + N + 1)) : ℕ) = j
  rw [dite_eq_left hz]
  show ((hz.choose : Fin m) : ℕ) = j
  rw [hi]

/-- Every edge of a later reserve class lies inside a member of every earlier one. -/
theorem BestSys.edge_mem (h : BestSys c M m N G χ) {s a : ℕ} (hsa : s < a) (ha : a ≤ N) {u v : V} (huv : (col G χ (m + a)).Adj u v) :
    ∃ U ∈ members c M (col G χ (m + s)), u ∈ U ∧ v ∈ U := by
  classical
  by_contra hout
  have hG : G.Adj u v := huv.1
  have hcol : (χ s(u, v) : ℕ) = m + a := huv.2
  let χ' : Sym2 V → Fin (m + N + 1) := fun z => if z = s(u, v) then ⟨m + s, by omega⟩ else χ z
  have h1 : ∀ z, z ≠ s(u, v) → χ' z = χ z := fun z hz => ite_eq_right hz
  have h2 : (χ' s(u, v) : ℕ) = m + s := by simp [χ']
  have hsame : ∀ j, j ≠ m + a → j ≠ m + s → col G χ' j = col G χ j := by
    refine fun j hj1 hj2 => sys_col_congr fun z => ?_
    by_cases hz : z = s(u, v)
    · subst hz; omega
    · rw [h1 z hz]
  refine h.2 χ' (fun j hj => ?_) s (by omega) (fun t ht => ?_) ?_
  · rw [hsame j (by omega) (by omega)]; exact h.1 j hj
  · rw [hsame (m + t) (by omega) (by omega)]; exact sys_keyEQ_refl _
  · refine sys_keyLT (fun x y hxy => ⟨hxy.1, ?_⟩) (u := u) (v := v) (fun hf => ?_) ⟨hG, h2⟩ hout
    · have h3 : (χ s(x, y) : ℕ) = m + s := hxy.2
      rw [h1 _ fun hz => by rw [hz] at h3; omega]; exact h3
    · have h3 : (χ s(u, v) : ℕ) = m + s := hf.2
      omega

/-- Every member of a later reserve class lies inside a member of every earlier one. -/
theorem BestSys.member_subset (h : BestSys c M m N G χ) {s a : ℕ} (hsa : s < a) (ha : a ≤ N) {U : Finset V}
    (hU : U ∈ members c M (col G χ (m + a))) : ∃ U' ∈ members c M (col G χ (m + s)), U ⊆ U' := by
  classical
  by_contra hout
  obtain ⟨hM, hUc, -⟩ := mem_members.1 hU
  let χ' : Sym2 V → Fin (m + N + 1) := fun z =>
    if (χ z : ℕ) = m + a ∧ ∀ x ∈ z, x ∈ U then ⟨m + s, by omega⟩ else χ z
  have h1 : ∀ z, ¬ ((χ z : ℕ) = m + a ∧ ∀ x ∈ z, x ∈ U) → χ' z = χ z := fun z hz => ite_eq_right hz
  have h2 : ∀ z, ((χ z : ℕ) = m + a ∧ ∀ x ∈ z, x ∈ U) → (χ' z : ℕ) = m + s := fun z hz => by
    simp only [χ']; rw [ite_eq_left hz]
  have hsame : ∀ j, j ≠ m + a → j ≠ m + s → col G χ' j = col G χ j := by
    refine fun j hj1 hj2 => sys_col_congr fun z => ?_
    by_cases hz : (χ z : ℕ) = m + a ∧ ∀ x ∈ z, x ∈ U
    · have := h2 z hz; have := hz.1; omega
    · rw [h1 z hz]
  refine h.2 χ' (fun j hj => ?_) s (by omega) (fun t ht => ?_) (Or.inl ?_)
  · rw [hsame j (by omega) (by omega)]; exact h.1 j hj
  · rw [hsame (m + t) (by omega) (by omega)]; exact sys_keyEQ_refl _
  · have hle : col G χ (m + s) ≤ col G χ' (m + s) := by
      intro x y hxy
      have h3 : (χ s(x, y) : ℕ) = m + s := hxy.2
      refine ⟨hxy.1, ?_⟩
      rw [h1 _ fun hz => by have := hz.1; omega]; exact h3
    refine cover_lt (sys_cc_mono hle) hM (CC.congr (H := col G χ (m + a)) (fun x hx y hy hxy => ⟨hxy.1, ?_⟩) hUc) hout
    refine h2 _ ⟨hxy.2, fun z hz => ?_⟩
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact hx
    · exact hy

/-- The common exchange move: give the edge `uv` of class `j₀` to `R_s`, and all of `R_{s+1}` to class `j₀`. -/
theorem sys_move {s j₀ : ℕ} (hs : s + 1 ≤ N) (h0 : j₀ < m + s) {u v : V} (huv : (col G χ j₀).Adj u v)
    (hout : ¬ ∃ U ∈ members c M (col G χ (m + s)), u ∈ U ∧ v ∈ U) :
    ∃ χ' : Sym2 V → Fin (m + N + 1), (∀ j < m + s, j ≠ j₀ → col G χ' j = col G χ j) ∧
      col G χ' j₀ = (col G χ j₀ ⊔ col G χ (m + (s + 1))).deleteEdges {s(u, v)} ∧
      KeyLT c M (col G χ (m + s)) (col G χ' (m + s)) := by
  classical
  have hG : G.Adj u v := huv.1
  have hcol : (χ s(u, v) : ℕ) = j₀ := huv.2
  let χ' : Sym2 V → Fin (m + N + 1) := fun z =>
    if z = s(u, v) then ⟨m + s, by omega⟩ else if (χ z : ℕ) = m + (s + 1) then ⟨j₀, by omega⟩ else χ z
  have h1 : (χ' s(u, v) : ℕ) = m + s := by simp [χ']
  have h2 : ∀ z, z ≠ s(u, v) → (χ z : ℕ) = m + (s + 1) → (χ' z : ℕ) = j₀ := fun z hz hz' => by
    simp only [χ']; rw [ite_eq_right hz, ite_eq_left hz']
  have h3 : ∀ z, z ≠ s(u, v) → (χ z : ℕ) ≠ m + (s + 1) → χ' z = χ z := fun z hz hz' => by
    simp only [χ']; rw [ite_eq_right hz, ite_eq_right hz']
  refine ⟨χ', fun j hj hj0 => sys_col_congr fun z => ?_, ?_, ?_⟩
  · by_cases hz : z = s(u, v)
    · subst hz; omega
    · by_cases hz' : (χ z : ℕ) = m + (s + 1)
      · have := h2 z hz hz'; omega
      · rw [h3 z hz hz']
  · ext x y
    rw [SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj, Set.mem_singleton_iff]
    show (G.Adj x y ∧ (χ' s(x, y) : ℕ) = j₀) ↔
      ((G.Adj x y ∧ (χ s(x, y) : ℕ) = j₀) ∨ (G.Adj x y ∧ (χ s(x, y) : ℕ) = m + (s + 1))) ∧ ¬ s(x, y) = s(u, v)
    by_cases hz : s(x, y) = s(u, v)
    · rw [hz]
      constructor
      · rintro ⟨-, hf⟩; omega
      · rintro ⟨-, hf⟩; exact absurd rfl hf
    · by_cases hz' : (χ s(x, y) : ℕ) = m + (s + 1)
      · have := h2 _ hz hz'
        tauto
      · rw [h3 _ hz hz']; tauto
  · refine sys_keyLT (fun x y hxy => ⟨hxy.1, ?_⟩) (u := u) (v := v) (fun hf => ?_) ⟨hG, h1⟩ hout
    · have h4 : (χ s(x, y) : ℕ) = m + s := hxy.2
      rw [h3 _ (fun hz => by rw [hz] at h4; omega) (by omega)]; exact h4
    · have h4 : (χ s(u, v) : ℕ) = m + s := hf.2
      omega

/-- An edge of a finished class outside the members of `R_s` is critical in that class together with `R_{s+1}`. -/
theorem BestSys.critical_finished (h : BestSys c M m N G χ) {s j : ℕ} (hs : s + 1 ≤ N) (hj : j < m) {u v : V}
    (huv : (col G χ j).Adj u v) (hout : ¬ ∃ U ∈ members c M (col G χ (m + s)), u ∈ U ∧ v ∈ U) :
    ¬ CC c ((col G χ j ⊔ col G χ (m + (s + 1))).deleteEdges {s(u, v)}) univ := by
  intro hC
  obtain ⟨χ', h1, h2, h3⟩ := sys_move hs (by omega) huv hout
  refine h.2 χ' (fun i hi => ?_) s (by omega) (fun t ht => ?_) h3
  · by_cases hij : i = j
    · subst hij; rw [h2]; exact hC
    · rw [h1 i (by omega) hij]; exact h.1 i hi
  · rw [h1 (m + t) (by omega) (by omega)]; exact sys_keyEQ_refl _

/-- An edge of an earlier reserve class `R_a` outside the members of `R_s` but inside a member of `R_a` is critical in some member of `R_a`
containing it, with respect to `R_a` together with `R_{s+1}`. -/
theorem BestSys.critical_reserve (h : BestSys c M m N G χ) {a s : ℕ} (has : a < s) (hs : s + 1 ≤ N) {u v : V}
    (huv : (col G χ (m + a)).Adj u v) (hout : ¬ ∃ U ∈ members c M (col G χ (m + s)), u ∈ U ∧ v ∈ U)
    (hin : ∃ U ∈ members c M (col G χ (m + a)), u ∈ U ∧ v ∈ U) :
    ∃ U ∈ members c M (col G χ (m + a)), u ∈ U ∧ v ∈ U ∧
      ¬ CC c ((col G χ (m + a) ⊔ col G χ (m + (s + 1))).deleteEdges {s(u, v)}) U := by
  by_contra hcon
  push Not at hcon
  obtain ⟨χ', h1, h2, h3⟩ := sys_move hs (by omega) huv hout
  have hgood : GoodSys c m N G χ' := fun i hi => by
    rw [h1 i (by omega) (by omega)]; exact h.1 i hi
  have hkeep : ∀ x y, (col G χ (m + a)).Adj x y → s(x, y) ≠ s(u, v) → (col G χ' (m + a)).Adj x y := by
    intro x y hxy hne
    rw [h2, SimpleGraph.deleteEdges_adj]
    exact ⟨Or.inl hxy, hne⟩
  have hin' : ∀ x y u v : V, s(x, y) = s(u, v) → ∀ U : Finset V, x ∈ U → y ∈ U → u ∈ U ∧ v ∈ U := by
    intro x y u v hxy U hx hy
    rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx, hy⟩
    · exact ⟨hy, hx⟩
  have hCC : ∀ U ∈ members c M (col G χ (m + a)), CC c (col G χ' (m + a)) U := by
    intro U hU
    by_cases huU : u ∈ U ∧ v ∈ U
    · rw [h2]; exact hcon U hU huU.1 huU.2
    · exact (mem_members.1 hU).2.1.congr fun x hx y hy hxy =>
        hkeep x y hxy fun he => huU (hin' x y u v he U hx hy)
  have hlow : ∀ t < a, KeyEQ c M (col G χ (m + t)) (col G χ' (m + t)) := fun t ht => by
    rw [h1 (m + t) (by omega) (by omega)]; exact sys_keyEQ_refl _
  have hnot := h.2 χ' hgood a (by omega) hlow
  have hcov : cover c M (col G χ (m + a)) = cover c M (col G χ' (m + a)) :=
    (cover_mono hCC).eq_of_not_lt fun hlt => hnot (Or.inl hlt)
  have hmem := members_eq_of_cover hCC hcov
  have hle : outside c M (col G χ (m + a)) ≤ outside c M (col G χ' (m + a)) := by
    unfold outside
    rw [hmem]
    refine card_le_card fun e he => ?_
    rw [sys_mem_Eo] at he ⊢
    refine ⟨hkeep _ _ he.1 fun hee => he.2 ?_, he.2⟩
    obtain ⟨U, hU, hu, hv⟩ := hin
    exact ⟨U, hU, hin' u v _ _ hee.symm U hu hv⟩
  have hoe := hle.eq_of_not_lt fun hlt => hnot (Or.inr ⟨hcov, hlt⟩)
  refine h.2 χ' hgood s (by omega) (fun t ht => ?_) h3
  by_cases hta : t = a
  · subst hta; exact ⟨hcov, hoe⟩
  · rw [h1 (m + t) (by omega) (by omega)]; exact sys_keyEQ_refl _

end HighConn
