import AllN.Num

/-! # Zones, frontiers and tokens of one class -/

open Finset Packing HighConn

namespace AllN

variable {V : Type*} [Fintype V] [DecidableEq V] {c P l : ℕ} {χ : Sym2 V → Fin l} {j : ℕ}

open Tr

/-! ### pairs -/

theorem own_mem_cp {F : SimpleGraph V} {e : V × V} : e ∈ cp χ F j ↔ F.Adj e.1 e.2 ∧ (χ s(e.1, e.2) : ℕ) = j := by
  classical
  unfold cp
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

theorem own_cp_symm {F : SimpleGraph V} {u v : V} (h : (u, v) ∈ cp χ F j) : (v, u) ∈ cp χ F j := by
  rw [own_mem_cp] at h ⊢
  exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩

theorem own_mem_xp {F : SimpleGraph V} {S T : Finset V} {e : V × V} : e ∈ xp χ F j S T ↔
    e ∈ cp χ F j ∧ ((e.1 ∈ S \ T ∧ e.2 ∈ T \ S) ∨ (e.1 ∈ T \ S ∧ e.2 ∈ S \ T)) := mem_filter

theorem own_sub_cp {F : SimpleGraph V} {S T : Finset V} {e : V × V} : e ∈ cp χ (sub P F S T) j ↔
    e ∈ cp χ F j ∧ e.1 ∈ S ∧ e.2 ∈ S ∧ ¬ (P < T.card ∧ e.1 ∈ T ∧ e.2 ∈ T) := by
  rw [own_mem_cp, own_mem_cp]
  show (F.Adj e.1 e.2 ∧ _) ∧ _ ↔ _
  tauto

theorem own_l0_sub (t : Tr V) : l0 χ j t ⊆ cp χ t.nd.F j := by
  cases t with
  | leaf n => exact empty_subset _
  | dead n => exact Subset.rfl
  | one n S T t => exact filter_subset _ _
  | two n S T t r => exact filter_subset _ _

theorem own_zc_sub_cr (t : Tr V) : zc χ j t ⊆ cr χ j t := by
  unfold zc; split_ifs
  · exact empty_subset _
  · exact Subset.rfl

theorem own_zl_sub_lo (t : Tr V) : zl χ j t ⊆ lo χ j t := by
  unfold zl; split_ifs
  · exact empty_subset _
  · exact Subset.rfl

theorem own_cr_one (n : Nd V) (S T : Finset V) (t : Tr V) : cr χ j (one n S T t) = xp χ n.F j S T ∪ zc χ j t := rfl
theorem own_cr_two (n : Nd V) (S T : Finset V) (t r : Tr V) :
    cr χ j (two n S T t r) = xp χ n.F j S T ∪ (zc χ j t ∪ zc χ j r) := rfl
theorem own_lo_one (n : Nd V) (S T : Finset V) (t : Tr V) : lo χ j (one n S T t) = l0 χ j (one n S T t) ∪ zl χ j t := rfl
theorem own_lo_two (n : Nd V) (S T : Finset V) (t r : Tr V) :
    lo χ j (two n S T t r) = l0 χ j (two n S T t r) ∪ (zl χ j t ∪ zl χ j r) := rfl

theorem own_cr_cp {t : Tr V} (h : Ok c P χ t) : cr χ j t ⊆ cp χ t.nd.F j := by
  induction t with
  | leaf n => exact empty_subset _
  | dead n => exact empty_subset _
  | one n S T t ih =>
    obtain ⟨-, -, -, hF⟩ := h.loc.shape
    intro e he
    rw [own_cr_one, mem_union] at he
    rcases he with he | he
    · exact (own_mem_xp.1 he).1
    · have := ih h.kid1 (own_zc_sub_cr t he)
      rw [hF] at this
      exact (own_sub_cp.1 this).1
  | two n S T t r iht ihr =>
    obtain ⟨-, -, -, hF, -, hF'⟩ := h.loc.shape
    intro e he
    rw [own_cr_two, mem_union, mem_union] at he
    rcases he with he | he | he
    · exact (own_mem_xp.1 he).1
    · have := iht h.kidl (own_zc_sub_cr t he)
      rw [hF] at this
      exact (own_sub_cp.1 this).1
    · have := ihr h.kidr (own_zc_sub_cr r he)
      rw [hF'] at this
      exact (own_sub_cp.1 this).1

theorem own_lo_cp {t : Tr V} (h : Ok c P χ t) : lo χ j t ⊆ cp χ t.nd.F j := by
  induction t with
  | leaf n => exact empty_subset _
  | dead n => exact Subset.rfl
  | one n S T t ih =>
    obtain ⟨-, -, -, hF⟩ := h.loc.shape
    intro e he
    rw [own_lo_one, mem_union] at he
    rcases he with he | he
    · exact own_l0_sub _ he
    · have := ih h.kid1 (own_zl_sub_lo t he)
      rw [hF] at this
      exact (own_sub_cp.1 this).1
  | two n S T t r iht ihr =>
    obtain ⟨-, -, -, hF, -, hF'⟩ := h.loc.shape
    intro e he
    rw [own_lo_two, mem_union, mem_union] at he
    rcases he with he | he | he
    · exact own_l0_sub _ he
    · have := iht h.kidl (own_zl_sub_lo t he)
      rw [hF] at this
      exact (own_sub_cp.1 this).1
    · have := ihr h.kidr (own_zl_sub_lo r he)
      rw [hF'] at this
      exact (own_sub_cp.1 this).1

theorem own_xp_symm {F : SimpleGraph V} {S T : Finset V} {u v : V} (h : (u, v) ∈ xp χ F j S T) : (v, u) ∈ xp χ F j S T := by
  rw [own_mem_xp] at h ⊢
  exact ⟨own_cp_symm h.1, h.2.symm.imp And.symm And.symm⟩

theorem own_cr_symm (t : Tr V) {u v : V} (h : (u, v) ∈ cr χ j t) : (v, u) ∈ cr χ j t := by
  induction t with
  | leaf n => exact absurd h (notMem_empty _)
  | dead n => exact absurd h (notMem_empty _)
  | one n S T t ih =>
    rw [cr, mem_union] at h ⊢
    refine h.imp own_xp_symm fun h => ?_
    split_ifs at h ⊢
    · exact absurd h (notMem_empty _)
    · exact ih h
  | two n S T t r iht ihr =>
    rw [cr, mem_union, mem_union] at h ⊢
    refine h.imp own_xp_symm fun h => h.imp (fun h => ?_) (fun h => ?_)
    · split_ifs at h ⊢
      · exact absurd h (notMem_empty _)
      · exact iht h
    · split_ifs at h ⊢
      · exact absurd h (notMem_empty _)
      · exact ihr h

theorem own_l0_symm (t : Tr V) {u v : V} (h : (u, v) ∈ l0 χ j t) : (v, u) ∈ l0 χ j t := by
  cases t with
  | leaf n => exact absurd h (notMem_empty _)
  | dead n => exact own_cp_symm h
  | one n S T t =>
    rw [l0, mem_filter] at h ⊢
    exact ⟨own_cp_symm h.1, h.2.1.symm, fun h' => h.2.2 h'.symm⟩
  | two n S T t r =>
    rw [l0, mem_filter] at h ⊢
    exact ⟨own_cp_symm h.1, h.2.1.symm, h.2.2.symm⟩

theorem own_lo_symm (t : Tr V) {u v : V} (h : (u, v) ∈ lo χ j t) : (v, u) ∈ lo χ j t := by
  induction t with
  | leaf n => exact absurd h (notMem_empty _)
  | dead n => exact own_l0_symm _ h
  | one n S T t ih =>
    rw [lo, mem_union] at h ⊢
    refine h.imp (own_l0_symm _) fun h => ?_
    split_ifs at h ⊢
    · exact absurd h (notMem_empty _)
    · exact ih h
  | two n S T t r iht ihr =>
    rw [lo, mem_union, mem_union] at h ⊢
    refine h.imp (own_l0_symm _) fun h => h.imp (fun h => ?_) (fun h => ?_)
    · split_ifs at h ⊢
      · exact absurd h (notMem_empty _)
      · exact iht h
    · split_ifs at h ⊢
      · exact absurd h (notMem_empty _)
      · exact ihr h

/-- a pair of `F` at a split goes somewhere -/
theorem own_split_one {n : Nd V} {S T : Finset V} {t : Tr V} (h : Loc c P χ (one n S T t)) {e : V × V} (he : e ∈ cp χ n.F j) :
    e ∈ xp χ n.F j S T ∨ e ∈ l0 χ j (one n S T t) ∨ e ∈ cp χ t.nd.F j := by
  obtain ⟨hs, hT, -, hF⟩ := h.shape
  obtain ⟨h1, h2⟩ := h.inX e.1 e.2 (own_mem_cp.1 he).1
  have h1 : e.1 ∈ S ∪ T := by rw [hs.un]; exact h1
  have h2 : e.2 ∈ S ∪ T := by rw [hs.un]; exact h2
  rw [hF, own_sub_cp, own_mem_xp, l0, mem_filter]
  simp only [mem_union, mem_sdiff] at h1 h2 ⊢
  have : ¬ P < T.card := by omega
  tauto

theorem own_split_two {n : Nd V} {S T : Finset V} {t r : Tr V} (h : Loc c P χ (two n S T t r)) {e : V × V} (he : e ∈ cp χ n.F j) :
    e ∈ xp χ n.F j S T ∨ e ∈ l0 χ j (two n S T t r) ∨ e ∈ cp χ t.nd.F j ∨ e ∈ cp χ r.nd.F j := by
  obtain ⟨hs, hT, -, hF, -, hF'⟩ := h.shape
  obtain ⟨h1, h2⟩ := h.inX e.1 e.2 (own_mem_cp.1 he).1
  have h1 : e.1 ∈ S ∪ T := by rw [hs.un]; exact h1
  have h2 : e.2 ∈ S ∪ T := by rw [hs.un]; exact h2
  have hS := hs.bigS
  rw [hF, hF', own_sub_cp, own_sub_cp, own_mem_xp, l0, mem_filter]
  simp only [mem_union, mem_sdiff] at h1 h2 ⊢
  by_cases a1 : e.1 ∈ S <;> by_cases a2 : e.1 ∈ T <;> by_cases b1 : e.2 ∈ S <;> by_cases b2 : e.2 ∈ T <;>
    simp [a1, a2, b1, b2, hT, hS, he] at h1 h2 ⊢

/-! ### the frontier -/

theorem own_fr (hj : j < l) {t : Tr V} (h : Ok c P χ t) : ∀ D ∈ fr j t, D ⊆ t.nd.X ∧ P < D.card ∧
    ∃ F' : SimpleGraph V, CC c (col F' χ j) D ∧ ∀ e ∈ cp χ F' j, e ∈ cp χ t.nd.F j ∧ e ∉ zc χ j t := by
  have self : ∀ t : Tr V, Ok c P χ t → gd j t → t.nd.X ⊆ t.nd.X ∧ P < t.nd.X.card ∧
      ∃ F' : SimpleGraph V, CC c (col F' χ j) t.nd.X ∧ ∀ e ∈ cp χ F' j, e ∈ cp χ t.nd.F j ∧ e ∉ zc χ j t := by
    intro t h hg
    refine ⟨Subset.rfl, h.loc.big, t.nd.F, h.loc.cc j hj hg, fun e he => ⟨he, ?_⟩⟩
    unfold zc; rw [ite_eq_left hg]; exact notMem_empty _
  induction t with
  | leaf n => intro D hD; rw [mem_singleton.1 hD]; exact self _ h trivial
  | dead n =>
    intro D hD
    unfold fr at hD
    split_ifs at hD with hg
    · rw [mem_singleton.1 hD]; exact self _ h hg
    · exact absurd hD (notMem_empty _)
  | one n S T t ih =>
    obtain ⟨hs, -, hX, hF⟩ := h.loc.shape
    intro D hD
    unfold fr at hD
    split_ifs at hD with hg
    · rw [mem_singleton.1 hD]; exact self _ h hg
    · obtain ⟨a, b, F', d, f⟩ := ih h.kid1 D hD
      refine ⟨(hX ▸ a).trans (hs.un ▸ subset_union_left), b, F', d, fun e he => ?_⟩
      obtain ⟨g1, g2⟩ := f e he
      rw [hF, own_sub_cp] at g1
      refine ⟨g1.1, ?_⟩
      unfold zc
      rw [ite_eq_right hg, own_cr_one, mem_union, own_mem_xp, mem_sdiff, mem_sdiff, mem_sdiff, mem_sdiff]
      tauto
  | two n S T t r iht ihr =>
    obtain ⟨hs, hT, hX, hF, hX', hF'⟩ := h.loc.shape
    intro D hD
    unfold fr at hD
    split_ifs at hD with hg
    · rw [mem_singleton.1 hD]; exact self _ h hg
    · have k1 : ∀ e, e ∈ zc χ j t → e ∈ cp χ (sub P n.F S T) j := fun e he => hF ▸ own_cr_cp h.kidl (own_zc_sub_cr t he)
      have k2 : ∀ e, e ∈ zc χ j r → e ∈ cp χ (sub P n.F T S) j := fun e he => hF' ▸ own_cr_cp h.kidr (own_zc_sub_cr r he)
      have hS := hs.bigS
      rcases mem_union.1 hD with hD | hD
      · obtain ⟨a, b, F', d, f⟩ := iht h.kidl D hD
        refine ⟨(hX ▸ a).trans (hs.un ▸ subset_union_left), b, F', d, fun e he => ?_⟩
        obtain ⟨g1, g2⟩ := f e he
        rw [hF, own_sub_cp] at g1
        refine ⟨g1.1, ?_⟩
        have k3 := k2 e
        rw [own_sub_cp] at k3
        unfold zc
        rw [ite_eq_right hg, own_cr_two, mem_union, mem_union, own_mem_xp, mem_sdiff, mem_sdiff, mem_sdiff, mem_sdiff]
        tauto
      · obtain ⟨a, b, F', d, f⟩ := ihr h.kidr D hD
        refine ⟨(hX' ▸ a).trans (hs.un ▸ subset_union_right), b, F', d, fun e he => ?_⟩
        obtain ⟨g1, g2⟩ := f e he
        rw [hF', own_sub_cp] at g1
        refine ⟨g1.1, ?_⟩
        have k3 := k1 e
        rw [own_sub_cp] at k3
        unfold zc
        rw [ite_eq_right hg, own_cr_two, mem_union, mem_union, own_mem_xp, mem_sdiff, mem_sdiff, mem_sdiff, mem_sdiff]
        tauto

theorem own_fk (hj : j < l) {t : Tr V} (h : Ok c P χ t) : ∀ D ∈ fk j t, D ⊆ t.nd.X ∧ P < D.card ∧
    ∃ F' : SimpleGraph V, CC c (col F' χ j) D ∧ ∀ e ∈ cp χ F' j, e ∈ cp χ t.nd.F j ∧ e ∉ cr χ j t := by
  cases t with
  | leaf n => intro D hD; exact absurd hD (notMem_empty _)
  | dead n => intro D hD; exact absurd hD (notMem_empty _)
  | one n S T t =>
    obtain ⟨hs, -, hX, hF⟩ := h.loc.shape
    intro D hD
    obtain ⟨a, b, F', d, f⟩ := own_fr hj h.kid1 D hD
    refine ⟨(hX ▸ a).trans (hs.un ▸ subset_union_left), b, F', d, fun e he => ?_⟩
    obtain ⟨g1, g2⟩ := f e he
    rw [hF, own_sub_cp] at g1
    refine ⟨g1.1, ?_⟩
    rw [own_cr_one, mem_union, own_mem_xp, mem_sdiff, mem_sdiff, mem_sdiff, mem_sdiff]
    tauto
  | two n S T t r =>
    obtain ⟨hs, hT, hX, hF, hX', hF'⟩ := h.loc.shape
    intro D hD
    have k1 : ∀ e, e ∈ zc χ j t → e ∈ cp χ (sub P n.F S T) j := fun e he => hF ▸ own_cr_cp h.kidl (own_zc_sub_cr t he)
    have k2 : ∀ e, e ∈ zc χ j r → e ∈ cp χ (sub P n.F T S) j := fun e he => hF' ▸ own_cr_cp h.kidr (own_zc_sub_cr r he)
    have hS := hs.bigS
    rcases mem_union.1 hD with hD | hD
    · obtain ⟨a, b, F', d, f⟩ := own_fr hj h.kidl D hD
      refine ⟨(hX ▸ a).trans (hs.un ▸ subset_union_left), b, F', d, fun e he => ?_⟩
      obtain ⟨g1, g2⟩ := f e he
      rw [hF, own_sub_cp] at g1
      refine ⟨g1.1, ?_⟩
      have k3 := k2 e
      rw [own_sub_cp] at k3
      rw [own_cr_two, mem_union, mem_union, own_mem_xp, mem_sdiff, mem_sdiff, mem_sdiff, mem_sdiff]
      tauto
    · obtain ⟨a, b, F', d, f⟩ := own_fr hj h.kidr D hD
      refine ⟨(hX' ▸ a).trans (hs.un ▸ subset_union_right), b, F', d, fun e he => ?_⟩
      obtain ⟨g1, g2⟩ := f e he
      rw [hF', own_sub_cp] at g1
      refine ⟨g1.1, ?_⟩
      have k3 := k1 e
      rw [own_sub_cp] at k3
      rw [own_cr_two, mem_union, mem_union, own_mem_xp, mem_sdiff, mem_sdiff, mem_sdiff, mem_sdiff]
      tauto

/-- (T): members overlap little -/
def TT (c : ℕ) (𝓓 : Finset (Finset V)) : Prop :=
  ∀ S ⊆ 𝓓, S.Nonempty → ∑ D ∈ S, D.card + (c - 1) ≤ (S.biUnion id).card + (c - 1) * S.card

theorem own_TT_single (X : Finset V) : TT c {X} := by
  intro S hS hne
  rcases subset_singleton_iff.1 hS with h | h
  · exact absurd h hne.ne_empty
  · subst h; simp

theorem own_TT_union {𝓐 𝓑 : Finset (Finset V)} {S T : Finset V} (hA : TT c 𝓐) (hB : TT c 𝓑) (hAS : ∀ D ∈ 𝓐, D ⊆ S)
    (hBT : ∀ D ∈ 𝓑, D ⊆ T) (hST : (S ∩ T).card < c) (hbig : ∀ D ∈ 𝓐, c ≤ D.card) : TT c (𝓐 ∪ 𝓑) := by
  have hd : ∀ D, D ∈ 𝓐 → D ∈ 𝓑 → False := fun D h1 h2 => by
    have := card_le_card (subset_inter (hAS D h1) (hBT D h2))
    have := hbig D h1
    omega
  intro Q hQ hne
  set Q1 := Q.filter (· ∈ 𝓐) with hQ1
  set Q2 := Q.filter (· ∈ 𝓑) with hQ2
  have hdis : Disjoint Q1 Q2 := disjoint_left.2 fun D h1 h2 => hd D (mem_filter.1 h1).2 (mem_filter.1 h2).2
  have hU : Q1 ∪ Q2 = Q := by
    ext D
    rw [mem_union, mem_filter, mem_filter]
    refine ⟨fun h => h.elim And.left And.left, fun h => ?_⟩
    rcases mem_union.1 (hQ h) with h1 | h1
    · exact Or.inl ⟨h, h1⟩
    · exact Or.inr ⟨h, h1⟩
  have s1 : Q1 ⊆ 𝓐 := fun D h => (mem_filter.1 h).2
  have s2 : Q2 ⊆ 𝓑 := fun D h => (mem_filter.1 h).2
  rcases Q1.eq_empty_or_nonempty with e1 | n1
  · rw [e1, empty_union] at hU
    rw [← hU]; exact hB _ s2 (hU ▸ hne)
  rcases Q2.eq_empty_or_nonempty with e2 | n2
  · rw [e2, union_empty] at hU
    rw [← hU]; exact hA _ s1 (hU ▸ hne)
  have h1 := hA _ s1 n1
  have h2 := hB _ s2 n2
  rw [← hU, sum_union hdis, card_union_of_disjoint hdis, union_biUnion, mul_add]
  have h3 := card_union_add_card_inter (Q1.biUnion id) (Q2.biUnion id)
  have h4 : (Q1.biUnion id ∩ Q2.biUnion id).card ≤ (S ∩ T).card := by
    refine card_le_card (inter_subset_inter ?_ ?_)
    · exact biUnion_subset.2 fun D hD => hAS D (s1 hD)
    · exact biUnion_subset.2 fun D hD => hBT D (s2 hD)
  omega

theorem own_TT_fr (hP : c ≤ P) (hj : j < l) {t : Tr V} (h : Ok c P χ t) : TT c (fr j t) := by
  induction t with
  | leaf n => exact own_TT_single _
  | dead n =>
    unfold fr; split_ifs
    · exact own_TT_single _
    · intro S hS hne; exact absurd (subset_empty.1 hS) hne.ne_empty
  | one n S T t ih =>
    unfold fr; split_ifs
    · exact own_TT_single _
    · exact ih h.kid1
  | two n S T t r iht ihr =>
    obtain ⟨hs, hT, hX, hF, hX', hF'⟩ := h.loc.shape
    unfold fr; split_ifs
    · exact own_TT_single _
    · exact own_TT_union (iht h.kidl) (ihr h.kidr) (fun D hD => hX ▸ (own_fr hj h.kidl D hD).1)
        (fun D hD => hX' ▸ (own_fr hj h.kidr D hD).1) hs.cap fun D hD => hP.trans (own_fr hj h.kidl D hD).2.1.le

theorem own_TT_fk (hP : c ≤ P) (hj : j < l) {t : Tr V} (h : Ok c P χ t) : TT c (fk j t) := by
  cases t with
  | leaf n => intro S hS hne; exact absurd (subset_empty.1 hS) hne.ne_empty
  | dead n => intro S hS hne; exact absurd (subset_empty.1 hS) hne.ne_empty
  | one n S T t => exact own_TT_fr hP hj h.kid1
  | two n S T t r =>
    obtain ⟨hs, hT, hX, hF, hX', hF'⟩ := h.loc.shape
    exact own_TT_union (own_TT_fr hP hj h.kidl) (own_TT_fr hP hj h.kidr) (fun D hD => hX ▸ (own_fr hj h.kidl D hD).1)
      (fun D hD => hX' ▸ (own_fr hj h.kidr D hD).1) hs.cap fun D hD => hP.trans (own_fr hj h.kidl D hD).2.1.le

/-- every coloured pair crosses or is lost in the zone, or lies in a member of the frontier -/
theorem own_cover {t : Tr V} (h : Ok c P χ t) {e : V × V} (he : e ∈ cp χ t.nd.F j) :
    (e ∈ zc χ j t ∨ e ∈ zl χ j t) ∨ ∃ D ∈ fr j t, e.1 ∈ D ∧ e.2 ∈ D := by
  have self : ∀ t : Tr V, Ok c P χ t → e ∈ cp χ t.nd.F j → e.1 ∈ t.nd.X ∧ e.2 ∈ t.nd.X := fun t h he =>
    h.loc.inX e.1 e.2 (own_mem_cp.1 he).1
  induction t with
  | leaf n => exact Or.inr ⟨n.X, mem_singleton_self _, self _ h he⟩
  | dead n =>
    by_cases hg : gd j (dead n)
    · refine Or.inr ⟨n.X, ?_, self _ h he⟩
      unfold fr; rw [ite_eq_left hg]; exact mem_singleton_self _
    · refine Or.inl (Or.inr ?_)
      unfold zl; rw [ite_eq_right hg]; exact he
  | one n S T t ih =>
    by_cases hg : gd j (one n S T t)
    · refine Or.inr ⟨n.X, ?_, self _ h he⟩
      unfold fr; rw [ite_eq_left hg]; exact mem_singleton_self _
    · unfold zc zl fr
      rw [ite_eq_right hg, ite_eq_right hg, ite_eq_right hg, own_cr_one, own_lo_one, mem_union, mem_union]
      rcases own_split_one h.loc he with h1 | h1 | h1
      · tauto
      · tauto
      · have := ih h.kid1 h1; tauto
  | two n S T t r iht ihr =>
    by_cases hg : gd j (two n S T t r)
    · refine Or.inr ⟨n.X, ?_, self _ h he⟩
      unfold fr; rw [ite_eq_left hg]; exact mem_singleton_self _
    · unfold zc zl fr
      rw [ite_eq_right hg, ite_eq_right hg, ite_eq_right hg, own_cr_two, own_lo_two, mem_union, mem_union, mem_union, mem_union]
      rcases own_split_two h.loc he with h1 | h1 | h1 | h1
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inr (Or.inl h1))
      · rcases iht h.kidl h1 with (h2 | h2) | ⟨D, hD, h2⟩
        · exact Or.inl (Or.inl (Or.inr (Or.inl h2)))
        · exact Or.inl (Or.inr (Or.inr (Or.inl h2)))
        · exact Or.inr ⟨D, mem_union_left _ hD, h2⟩
      · rcases ihr h.kidr h1 with (h2 | h2) | ⟨D, hD, h2⟩
        · exact Or.inl (Or.inl (Or.inr (Or.inr h2)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr h2)))
        · exact Or.inr ⟨D, mem_union_right _ hD, h2⟩

theorem own_cover_root {t : Tr V} (h : Ok c P χ t) (hn : ∀ n, t ≠ leaf n) {e : V × V} (he : e ∈ cp χ t.nd.F j) :
    (e ∈ cr χ j t ∨ e ∈ lo χ j t) ∨ ∃ D ∈ fk j t, e.1 ∈ D ∧ e.2 ∈ D := by
  cases t with
  | leaf n => exact absurd rfl (hn n)
  | dead n => exact Or.inl (Or.inr he)
  | one n S T t =>
    rw [own_cr_one, own_lo_one, mem_union, mem_union]
    rcases own_split_one h.loc he with h1 | h1 | h1
    · tauto
    · tauto
    · have := own_cover h.kid1 h1
      simp only [fk]
      tauto
  | two n S T t r =>
    rw [own_cr_two, own_lo_two, mem_union, mem_union, mem_union, mem_union]
    rcases own_split_two h.loc he with h1 | h1 | h1 | h1
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases own_cover h.kidl h1 with (h2 | h2) | ⟨D, hD, h2⟩
      · exact Or.inl (Or.inl (Or.inr (Or.inl h2)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h2)))
      · exact Or.inr ⟨D, mem_union_left _ hD, h2⟩
    · rcases own_cover h.kidr h1 with (h2 | h2) | ⟨D, hD, h2⟩
      · exact Or.inl (Or.inl (Or.inr (Or.inr h2)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr h2)))
      · exact Or.inr ⟨D, mem_union_right _ hD, h2⟩

/-! ### osum -/

theorem own_osum_le {f g : Tr V → ℕ} {t : Tr V} (h : ∀ A, Sub A t → gd j A → (∀ n, A ≠ leaf n) → f A ≤ g A) :
    osum j f t ≤ osum j g t := by
  induction t with
  | leaf n => exact le_rfl
  | dead n =>
    unfold osum; split_ifs with hg
    · exact h _ (Sub.refl _) hg (fun _ => by simp)
    · exact le_rfl
  | one n S T t ih =>
    have := ih fun A hA => h A (Sub.one n S T hA)
    unfold osum; split_ifs with hg
    · exact Nat.add_le_add (h _ (Sub.refl _) hg (fun _ => by simp)) this
    · omega
  | two n S T t r iht ihr =>
    have h1 := iht fun A hA => h A (Sub.left n S T r hA)
    have h2 := ihr fun A hA => h A (Sub.right n S T t hA)
    unfold osum; split_ifs with hg
    · exact Nat.add_le_add (h _ (Sub.refl _) hg (fun _ => by simp)) (by omega)
    · omega

theorem own_osum_add (f g : Tr V → ℕ) (t : Tr V) : osum j (fun A => f A + g A) t = osum j f t + osum j g t := by
  induction t with
  | leaf n => rfl
  | dead n => unfold osum; split_ifs <;> rfl
  | one n S T t ih => unfold osum; rw [ih]; split_ifs <;> omega
  | two n S T t r iht ihr => unfold osum; rw [iht, ihr]; split_ifs <;> omega

theorem own_osum_mul (a : ℕ) (f : Tr V → ℕ) (t : Tr V) : osum j (fun A => a * f A) t = a * osum j f t := by
  induction t with
  | leaf n => simp [osum]
  | dead n => unfold osum; split_ifs <;> simp
  | one n S T t ih => unfold osum; rw [ih]; split_ifs <;> simp [mul_add]
  | two n S T t r iht ihr => unfold osum; rw [iht, ihr]; split_ifs <;> simp [mul_add]

end AllN
