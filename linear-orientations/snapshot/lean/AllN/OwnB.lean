import AllN.OwnA
import HighConn.Basic

/-! # The bounds for one class -/

open Finset Packing HighConn

namespace AllN

variable {V : Type*} [Fintype V] [DecidableEq V] {c P l : ℕ} {χ : Sym2 V → Fin l} {j : ℕ}

open Tr

theorem own_mem_tk {t : Tr V} {x : V} : x ∈ tk j t ↔ x ∈ t.nd.X ∧ ∀ D ∈ fk j t, x ∉ D := mem_filter

theorem own_tk_card (hj : j < l) {t : Tr V} (h : Ok c P χ t) : (tk j t).card + ((fk j t).biUnion id).card = t.nd.X.card := by
  have h1 : (fk j t).biUnion id ⊆ t.nd.X := biUnion_subset.2 fun D hD => (own_fk hj h D hD).1
  have h2 : tk j t = t.nd.X \ (fk j t).biUnion id := by
    ext x
    rw [own_mem_tk, mem_sdiff, mem_biUnion]
    simp only [id, not_exists, not_and]
  rw [h2, card_sdiff_add_card_eq_card h1]

/-- the graph of the crossing pairs of a zone -/
def crG (χ : Sym2 V → Fin l) (j : ℕ) (t : Tr V) : SimpleGraph V where
  Adj u v := (u, v) ∈ cr χ j t ∧ u ≠ v
  symm := ⟨fun _ _ h => ⟨own_cr_symm t h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

theorem own_opairs {t : Tr V} (h : Ok c P χ t) : opairs (crG χ j t) t.nd.X = cr χ j t := by
  classical
  ext ⟨u, v⟩
  unfold opairs
  rw [mem_filter, mem_product]
  constructor
  · exact fun h => h.2.1
  · intro he
    have h1 := (own_mem_cp.1 (own_cr_cp h he)).1
    exact ⟨h.loc.inX u v h1, he, h1.ne⟩

/-- **Critical edges of a zone** (Lemmas R and R0). -/
theorem own_crit (hc : 2 ≤ c) (hP : 2 * c ≤ P) (hj : j < l) {t : Tr V} (h : Ok c P χ t) (hg : gd j t) :
    (cr χ j t).card + 2 * ∑ D ∈ fk j t, D.card + 2 * (tk j t).card + 2 * c ≤
      2 * c * ((fk j t).card + (tk j t).card) + 2 * t.nd.X.card + 2 * c * (if fk j t = ∅ then 1 else 0) := by
  classical
  have hH := h.loc.cc j hj hg
  have hM : crG χ j t ≤ col t.nd.F χ j := fun u v huv => own_mem_cp.1 (own_cr_cp h huv.1)
  have hcr := h.loc.crit j hj hg
  rcases (fk j t).eq_empty_or_nonempty with he | hne
  · have htk : (tk j t).card = t.nd.X.card := by
      have := own_tk_card hj h
      rw [he] at this
      simpa using this
    have h1 := lemmaK (c := c) (by omega) hH (F := crG χ j t) ∅ (fun D hD => absurd hD (notMem_empty _)) hM
      (fun _ _ _ _ _ D hD => absurd hD (notMem_empty _)) (by
        intro u hu v hv huv hC
        obtain ⟨S, T, hU, hcap, hu', hv', hno⟩ := hcr u v huv.1
        have h2 := hC.2 (S \ T) (T \ S) ⟨u, hu'⟩ ⟨v, hv'⟩ disjoint_sdiff_sdiff
          (union_subset (sdiff_subset.trans (hU ▸ subset_union_left)) (sdiff_subset.trans (hU ▸ subset_union_right)))
          (by
            intro a ha b hb hab
            rw [SimpleGraph.deleteEdges_adj] at hab
            obtain ⟨rfl, rfl⟩ := hno a ha b hb hab.1
            exact hab.2 rfl)
        have h3 : t.nd.X \ (S \ T ∪ T \ S) ⊆ S ∩ T := by
          intro x hx
          rw [← hU] at hx
          simp only [mem_sdiff, mem_union, mem_inter] at hx ⊢
          tauto
        have := card_le_card h3
        omega)
    have h2 : loose (∅ : Finset (Finset V)) t.nd.X = t.nd.X := by simp [loose]
    rw [h2, card_empty, zero_add] at h1
    have h3 : (cr χ j t).card ≤ 2 * (c * t.nd.X.card) := by
      refine le_trans (le_of_eq ?_) h1
      rw [← own_opairs h]
      unfold opairs
      congr 1
    rw [he, htk, ite_eq_left rfl]
    simp only [sum_empty, card_empty, zero_add, mul_zero, add_zero, mul_one]
    rw [mul_assoc]
    omega
  · have h1 := lemmaR hc hH (fk j t) hne (M := crG χ j t)
      (fun D hD => ⟨(own_fk hj h D hD).1, by have := (own_fk hj h D hD).2.1; omega⟩) (own_TT_fk (by omega) hj h) hM (by
        intro u hu v hv huv
        obtain ⟨S, T, hU, hcap, hu', hv', hno⟩ := hcr u v huv.1
        refine ⟨S, T, hU, by omega, hu', hv', hno, fun D hD => ?_⟩
        obtain ⟨hDX, -, F', hF', hF''⟩ := own_fk hj h D hD
        have h2 := bas_cut hF' (A := S \ T) (B := T \ S) disjoint_sdiff_sdiff (by
          intro a ha b hb hab
          obtain ⟨h3, h4⟩ := hF'' (a, b) (own_mem_cp.2 hab)
          obtain ⟨rfl, rfl⟩ := hno a ha b hb (own_mem_cp.1 h3)
          exact h4 huv.1) (by
            refine lt_of_le_of_lt (card_le_card ?_) hcap
            intro x hx
            have h3 := hDX (mem_sdiff.1 hx).1
            rw [← hU] at h3
            simp only [mem_sdiff, mem_union, mem_inter] at hx h3 ⊢
            tauto)
        rw [not_and_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty] at h2
        have h5 : ∀ x ∈ D, x ∈ S ∨ x ∈ T := fun x hx => mem_union.1 (hU ▸ hDX hx)
        rcases h2 with h2 | h2
        · right
          intro x hx
          by_contra hxT
          exact notMem_empty x (h2 ▸ mem_inter.2 ⟨mem_sdiff.2 ⟨(h5 x hx).resolve_right hxT, hxT⟩, hx⟩)
        · left
          intro x hx
          by_contra hxS
          exact notMem_empty x (h2 ▸ mem_inter.2 ⟨mem_sdiff.2 ⟨(h5 x hx).resolve_left hxS, hxS⟩, hx⟩))
    rw [own_opairs h] at h1
    rw [ite_eq_right hne.ne_empty]
    change _ + 2 * (_ + ((tk j t).card : ℤ) - _) + _ ≤ 2 * (c : ℤ) * (_ + ((tk j t).card : ℤ)) at h1
    zify
    push_cast at h1
    linarith

theorem own_sum_fk {t : Tr V} (h : Ok c P χ t) (hP : c ≤ P) (hj : j < l) {n : Nd V} {S T : Finset V} {r : Tr V}
    (h2 : Ok c P χ (two n S T t r)) : Disjoint (fr j t) (fr j r) := by
  obtain ⟨hs, hT, hX, hF, hX', hF'⟩ := h2.loc.shape
  refine disjoint_left.2 fun D hD hD' => ?_
  have a := own_fr hj h2.kidl D hD
  have b := own_fr hj h2.kidr D hD'
  have := card_le_card (subset_inter (hX ▸ a.1) (hX' ▸ b.1))
  have := hs.cap
  have := a.2.1
  omega

/-- number of good nodes with nothing good below -/
noncomputable def zj (j : ℕ) (t : Tr V) : ℕ := by
  classical exact osum j (fun A => if fk j A = ∅ then 1 else 0) t

open Classical in
theorem own_zj_dead (n : Nd V) : zj j (dead n) = if gd j (dead n) then 1 else 0 := by
  unfold zj; simp only [osum, fk, if_true]

open Classical in
theorem own_zj_one (n : Nd V) (S T : Finset V) (t : Tr V) :
    zj j (one n S T t) = (if gd j (one n S T t) then (if fr j t = ∅ then 1 else 0) else 0) + zj j t := rfl

open Classical in
theorem own_zj_two (n : Nd V) (S T : Finset V) (t r : Tr V) :
    zj j (two n S T t r) = (if gd j (two n S T t r) then (if fr j t ∪ fr j r = ∅ then 1 else 0) else 0) + (zj j t + zj j r) := rfl

theorem own_own (hc : 2 ≤ c) (hP : 2 * c ≤ P) (hj : j < l) {t : Tr V} (h : Ok c P χ t) :
    osum j (fun A => (cr χ j A).card) t + 2 * c * (fr j t).card + 2 * ∑ v, lv v t ≤
      2 * c * ka t + 2 * (c - 1) * osum j (fun A => (tk j A).card) t + 2 * ∑ D ∈ fr j t, D.card + 2 * c * zj j t := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction t with
  | leaf n =>
    simp only [osum, fr, ka, zj, lv, num_ite_sum, sum_singleton, card_singleton]
    omega
  | dead n =>
    by_cases hg : gd j (dead n)
    · have h1 := own_crit hc hP hj h hg
      have e1 : (tk j (dead n)).card = n.X.card := by
        have := own_tk_card hj h
        simpa [fk] using (show (tk j (dead n)).card + _ = n.X.card from this)
      simp only [osum, fr, ka, zj, lv, ite_eq_left hg, cr, fk, sum_singleton, card_singleton, sum_const_zero, card_empty] at h1 ⊢
      simp only [if_true]
      omega
    · simp only [osum, fr, ka, zj, lv, ite_eq_right hg]
      simp
  | one n S T t ih =>
    have h1 := ih h.kid1
    by_cases hg : gd j (one n S T t)
    · have h2 := own_crit hc hP hj h hg
      have h3 := own_tk_card hj h
      simp only [osum, fr, ka, zj, lv, ite_eq_left hg, fk, sum_singleton, card_singleton] at h1 h2 ⊢
      have e : (one n S T t).nd.X = n.X := rfl
      rw [e] at h2
      simp only [mul_add, add_mul] at h1 h2 ⊢
      omega
    · simp only [osum, fr, ka, zj, lv, ite_eq_right hg, zero_add] at h1 ⊢
      exact h1
  | two n S T t r iht ihr =>
    have h1 := iht h.kidl
    have h1' := ihr h.kidr
    have hd := own_sum_fk h.kidl (by omega) hj h (j := j)
    by_cases hg : gd j (two n S T t r)
    · have h2 := own_crit hc hP hj h hg
      have h3 := own_tk_card hj h
      simp only [osum, fr, ka, zj, lv, ite_eq_left hg, fk, sum_singleton, card_singleton, sum_union hd, card_union_of_disjoint hd,
        sum_add_distrib] at h1 h1' h2 ⊢
      have e : (two n S T t r).nd.X = n.X := rfl
      rw [e] at h2
      simp only [mul_add, add_mul] at h1 h1' h2 ⊢
      omega
    · simp only [osum, fr, ka, zj, lv, ite_eq_right hg, zero_add, sum_union hd, card_union_of_disjoint hd, sum_add_distrib] at h1 h1' ⊢
      simp only [mul_add, add_mul] at h1 h1' ⊢
      omega

/-! ### tokens -/

/-- union of the frontier -/
noncomputable def Uf (j : ℕ) (t : Tr V) : Finset V := (fr j t).biUnion id

theorem own_Uf_sub (hj : j < l) {t : Tr V} (h : Ok c P χ t) : Uf j t ⊆ t.nd.X :=
  biUnion_subset.2 fun D hD => (own_fr hj h D hD).1

theorem own_Uf_good {t : Tr V} (hg : gd j t) : Uf j t = t.nd.X := by
  unfold Uf
  cases t with
  | leaf n => simp [fr, nd]
  | dead n => simp only [fr, ite_eq_left hg]; simp [nd]
  | one n S T t => simp only [fr, ite_eq_left hg]; simp [nd]
  | two n S T t r => simp only [fr, ite_eq_left hg]; simp [nd]

theorem own_Uf_one {n : Nd V} {S T : Finset V} {t : Tr V} (hg : ¬ gd j (one n S T t)) : Uf j (one n S T t) = Uf j t := by
  unfold Uf; simp only [fr, ite_eq_right hg]

theorem own_Uf_two {n : Nd V} {S T : Finset V} {t r : Tr V} (hg : ¬ gd j (two n S T t r)) :
    Uf j (two n S T t r) = Uf j t ∪ Uf j r := by
  unfold Uf; simp only [fr, ite_eq_right hg]; rw [union_biUnion]

theorem own_tk_one {n : Nd V} {S T : Finset V} {t : Tr V} {x : V} : x ∈ tk j (one n S T t) ↔ x ∈ n.X ∧ x ∉ Uf j t := by
  rw [own_mem_tk]; unfold Uf; rw [mem_biUnion]; simp only [id, fk, not_exists, not_and]; rfl

theorem own_tk_two {n : Nd V} {S T : Finset V} {t r : Tr V} {x : V} :
    x ∈ tk j (two n S T t r) ↔ x ∈ n.X ∧ x ∉ Uf j t ∧ x ∉ Uf j r := by
  rw [own_mem_tk]; unfold Uf; rw [mem_biUnion, mem_biUnion]
  simp only [id, fk, not_exists, not_and, mem_union, or_imp, forall_and]; rfl

theorem own_tau (hj : j < l) {t : Tr V} (h : Ok c P χ t) :
    osum j (fun A => (tk j A).card) t + ∑ v, lv v t ≤ (Uf j t).card + ∑ v, bb v t := by
  induction t with
  | leaf n => rw [own_Uf_good (show gd j (leaf n) from trivial)]; simp only [osum, lv, num_ite_sum]; simp [nd]
  | dead n =>
    by_cases hg : gd j (dead n)
    · rw [own_Uf_good hg]
      simp only [osum, ite_eq_left hg, lv, sum_const_zero]
      have := own_tk_card hj h
      omega
    · simp [osum, ite_eq_right hg, lv]
  | one n S T t ih =>
    obtain ⟨hs, -, hX, -⟩ := h.loc.shape
    have h1 := ih h.kid1
    by_cases hg : gd j (one n S T t)
    · rw [own_Uf_good hg]
      simp only [osum, ite_eq_left hg, lv, bb]
      have h2 : (tk j (one n S T t)).card + (Uf j t).card ≤ n.X.card := (own_tk_card hj h).le
      show _ ≤ n.X.card + _
      omega
    · rw [own_Uf_one hg]
      simp only [osum, ite_eq_right hg, lv, bb, zero_add]
      exact h1
  | two n S T t r iht ihr =>
    obtain ⟨hs, -, hX, -, hX', -⟩ := h.loc.shape
    have h1 := iht h.kidl
    have h2 := ihr h.kidr
    have h3 := card_union_add_card_inter (Uf j t) (Uf j r)
    have h4 : (Uf j t ∩ Uf j r).card ≤ (S ∩ T).card :=
      card_le_card (inter_subset_inter (hX ▸ own_Uf_sub hj h.kidl) (hX' ▸ own_Uf_sub hj h.kidr))
    by_cases hg : gd j (two n S T t r)
    · rw [own_Uf_good hg]
      simp only [osum, ite_eq_left hg, lv, bb, sum_add_distrib, num_ite_sum]
      have h5 : (tk j (two n S T t r)).card + (Uf j t ∪ Uf j r).card ≤ n.X.card := by
        have := (own_tk_card hj h).le
        simp only [fk, union_biUnion] at this
        exact this
      show _ ≤ n.X.card + _
      omega
    · rw [own_Uf_two hg]
      simp only [osum, ite_eq_right hg, lv, bb, zero_add, sum_add_distrib, num_ite_sum]
      omega

open Classical in
/-- tokens in `J` not covered by a small pair; `K` is the set of vertices covered so far -/
noncomputable def unc (p : ℕ) (J : Finset V) (j : ℕ) : Finset V → Tr V → ℕ
  | _, leaf _ => 0
  | K, dead n => if gd j (dead n) then ((tk j (dead n) ∩ J) \ K).card else 0
  | K, one n S T t => (if gd j (one n S T t) then ((tk j (one n S T t) ∩ J) \ K).card else 0) + unc p J j K t
  | K, two n S T t r => (if gd j (two n S T t r) then ((tk j (two n S T t r) ∩ J) \ K).card else 0) +
      (unc p J j (if rh t ≤ p then K ∪ (S ∩ T) else K) t + unc p J j (if ¬ rh t ≤ p ∧ rh r ≤ p then K ∪ (S ∩ T) else K) r)

omit [Fintype V] in
theorem own_set1 (J K : Finset V) {S T U1 U2 : Finset V} (u1 : U1 ⊆ S) (u2 : U2 ⊆ T) :
    ((J \ (K ∪ (S ∩ T))) ∩ U1).card + ((J \ K) ∩ U2).card ≤ ((J \ K) ∩ (U1 ∪ U2)).card := by
  rw [← card_union_of_disjoint]
  · refine card_le_card (union_subset ?_ ?_)
    · exact inter_subset_inter (sdiff_subset_sdiff Subset.rfl subset_union_left) subset_union_left
    · exact inter_subset_inter Subset.rfl subset_union_right
  · refine disjoint_left.2 fun x hx hx' => ?_
    rw [mem_inter, mem_sdiff, mem_union, mem_inter] at hx
    exact hx.1.2 (Or.inr ⟨u1 hx.2, u2 (mem_inter.1 hx').2⟩)

theorem own_unc (hc : 1 ≤ c) (hj : j < l) (p : ℕ) (J : Finset V) {t : Tr V} (h : Ok c P χ t) (K : Finset V) :
    unc p J j K t ≤ ((J \ K) ∩ Uf j t).card + (c - 1) * bg p t := by
  classical
  induction t generalizing K with
  | leaf n => simp [unc]
  | dead n =>
    by_cases hg : gd j (dead n)
    · rw [own_Uf_good hg]
      simp only [unc, ite_eq_left hg]
      refine le_trans (card_le_card fun x hx => ?_) (Nat.le_add_right _ _)
      simp only [mem_sdiff, mem_inter, own_mem_tk] at hx ⊢
      tauto
    · simp [unc, ite_eq_right hg]
  | one n S T t ih =>
    obtain ⟨hs, -, hX, -⟩ := h.loc.shape
    have h1 := ih h.kid1 K
    by_cases hg : gd j (one n S T t)
    · rw [own_Uf_good hg]
      simp only [unc, ite_eq_left hg, bg]
      have h2 : ((tk j (one n S T t) ∩ J) \ K).card + ((J \ K) ∩ Uf j t).card ≤ ((J \ K) ∩ (one n S T t).nd.X).card := by
        rw [← card_union_of_disjoint]
        · refine card_le_card fun x hx => ?_
          have h3 : x ∈ Uf j t → x ∈ t.nd.X := fun h' => own_Uf_sub hj h.kid1 h'
          have h4 : x ∈ S → x ∈ n.X := fun h => hs.un ▸ mem_union_left _ h
          rw [hX] at h3
          show x ∈ (J \ K) ∩ n.X
          simp only [mem_union, mem_sdiff, mem_inter, own_tk_one] at hx ⊢
          tauto
        · refine disjoint_left.2 fun x hx hx' => ?_
          simp only [mem_sdiff, mem_inter, own_tk_one] at hx hx'
          tauto
      omega
    · rw [own_Uf_one hg]
      simp only [unc, ite_eq_right hg, zero_add, bg]
      exact h1
  | two n S T t r iht ihr =>
    obtain ⟨hs, -, hX, -, hX', -⟩ := h.loc.shape
    have h1 := iht h.kidl (if rh t ≤ p then K ∪ (S ∩ T) else K)
    have h2 := ihr h.kidr (if ¬ rh t ≤ p ∧ rh r ≤ p then K ∪ (S ∩ T) else K)
    have hcap := hs.cap
    have u1 := own_Uf_sub hj h.kidl
    have u2 := own_Uf_sub hj h.kidr
    rw [hX] at u1
    rw [hX'] at u2
    -- the two parts together
    have h3 : unc p J j (if rh t ≤ p then K ∪ (S ∩ T) else K) t + unc p J j (if ¬ rh t ≤ p ∧ rh r ≤ p then K ∪ (S ∩ T) else K) r ≤
        ((J \ K) ∩ (Uf j t ∪ Uf j r)).card + (c - 1) * bg p (two n S T t r) := by
      simp only [bg]
      rw [mul_add, mul_add]
      by_cases a : rh t ≤ p
      · rw [ite_eq_left a] at h1 ⊢
        rw [ite_eq_right (by tauto)] at h2 ⊢
        have : ((J \ (K ∪ (S ∩ T))) ∩ Uf j t).card + ((J \ K) ∩ Uf j r).card ≤ ((J \ K) ∩ (Uf j t ∪ Uf j r)).card := by
          exact own_set1 J K u1 u2
        omega
      · rw [ite_eq_right a] at h1 ⊢
        by_cases b : rh r ≤ p
        · rw [ite_eq_left ⟨a, b⟩] at h2 ⊢
          have : ((J \ K) ∩ Uf j t).card + ((J \ (K ∪ (S ∩ T))) ∩ Uf j r).card ≤ ((J \ K) ∩ (Uf j t ∪ Uf j r)).card := by
            rw [add_comm, inter_comm S T, union_comm (Uf j t)]
            exact own_set1 J K u2 u1
          omega
        · rw [ite_eq_right (by tauto)] at h2 ⊢
          rw [ite_eq_left ⟨by omega, by omega⟩, mul_one]
          have h4 := card_union_add_card_inter ((J \ K) ∩ Uf j t) ((J \ K) ∩ Uf j r)
          rw [← inter_union_distrib_left] at h4
          have h5 : (((J \ K) ∩ Uf j t) ∩ ((J \ K) ∩ Uf j r)).card ≤ (S ∩ T).card :=
            card_le_card (inter_subset_inter (inter_subset_right.trans u1) (inter_subset_right.trans u2))
          omega
    by_cases hg : gd j (two n S T t r)
    · rw [own_Uf_good hg]
      simp only [unc, ite_eq_left hg]
      have h4 : ((tk j (two n S T t r) ∩ J) \ K).card + ((J \ K) ∩ (Uf j t ∪ Uf j r)).card ≤
          ((J \ K) ∩ (two n S T t r).nd.X).card := by
        rw [← card_union_of_disjoint]
        · refine card_le_card (union_subset ?_ ?_)
          · intro x hx
            rw [mem_sdiff, mem_inter, own_tk_two] at hx
            exact mem_inter.2 ⟨mem_sdiff.2 ⟨hx.1.2, hx.2⟩, hx.1.1.1⟩
          · refine inter_subset_inter Subset.rfl (union_subset ?_ ?_)
            · exact u1.trans (by show S ⊆ n.X; rw [← hs.un]; exact subset_union_left)
            · exact u2.trans (by show T ⊆ n.X; rw [← hs.un]; exact subset_union_right)
        · refine disjoint_left.2 fun x hx hx' => ?_
          rw [mem_sdiff, mem_inter, own_tk_two] at hx
          exact (mem_union.1 (mem_inter.1 hx').2).elim hx.1.1.2.1 hx.1.1.2.2
      omega
    · rw [own_Uf_two hg]
      simp only [unc, ite_eq_right hg, zero_add]
      exact h3

theorem own_zj (hj : j < l) {t : Tr V} (h : Ok c P χ t) : P * zj j t ≤ dl t ∧ (fr j t = ∅ → zj j t = 0 ∧ ∀ v, lv v t = 0) := by
  classical
  -- a good node with nothing good below: everything dies
  have key : ∀ t : Tr V, Ok c P χ t → (∀ v, lv v t = 0) → P ≤ dl t := by
    intro t h h0
    have h1 := num_total h
    simp only [h0, sum_const_zero, add_zero] at h1
    have := h.loc.big
    omega
  induction t with
  | leaf n => exact ⟨by simp [zj, osum], fun h => absurd h (singleton_ne_empty _)⟩
  | dead n =>
    refine ⟨?_, fun hf => ⟨?_, fun _ => rfl⟩⟩
    · have := key _ h fun _ => rfl
      rw [own_zj_dead]
      split_ifs <;> omega
    · simp only [fr] at hf
      split_ifs at hf with hg
      · exact absurd hf (singleton_ne_empty _)
      · rw [own_zj_dead, ite_eq_right hg]
  | one n S T t ih =>
    obtain ⟨h1, h2⟩ := ih h.kid1
    have e : dl t ≤ dl (one n S T t) := by rw [num_dl_one]; omega
    by_cases hg : gd j (one n S T t)
    · refine ⟨?_, fun hf => ?_⟩
      · by_cases hf : fr j t = ∅
        · obtain ⟨h3, h4⟩ := h2 hf
          have h5 := key _ h h4
          rw [own_zj_one, ite_eq_left hg, ite_eq_left hf, h3]
          omega
        · rw [own_zj_one, ite_eq_left hg, ite_eq_right hf, zero_add]
          omega
      · simp only [fr, ite_eq_left hg] at hf
        exact absurd hf (singleton_ne_empty _)
    · rw [own_zj_one, ite_eq_right hg, zero_add]
      simp only [ite_eq_right hg, fr, lv]
      exact ⟨h1.trans e, h2⟩
  | two n S T t r iht ihr =>
    obtain ⟨h1, h2⟩ := iht h.kidl
    obtain ⟨h1', h2'⟩ := ihr h.kidr
    have e : dl (two n S T t r) = dl t + dl r := num_dl_two _ _ _ _ _
    by_cases hg : gd j (two n S T t r)
    · refine ⟨?_, fun hf => ?_⟩
      · by_cases hf : fr j t ∪ fr j r = ∅
        · obtain ⟨a, b⟩ := union_eq_empty.1 hf
          obtain ⟨h3, h4⟩ := h2 a
          obtain ⟨h3', h4'⟩ := h2' b
          have h5 := key _ h (fun v => by simp only [lv, h4, h4'])
          rw [own_zj_two, ite_eq_left hg, ite_eq_left hf, h3, h3']
          omega
        · rw [own_zj_two, ite_eq_left hg, ite_eq_right hf, zero_add]
          rw [mul_add]
          omega
      · simp only [fr, ite_eq_left hg] at hf
        exact absurd hf (singleton_ne_empty _)
    · rw [own_zj_two, ite_eq_right hg, zero_add]
      simp only [ite_eq_right hg, fr, lv]
      refine ⟨by rw [mul_add]; omega, fun hf => ?_⟩
      obtain ⟨a, b⟩ := union_eq_empty.1 hf
      obtain ⟨h3, h4⟩ := h2 a
      obtain ⟨h3', h4'⟩ := h2' b
      exact ⟨by omega, fun v => by simp only [h4, h4']⟩

end AllN
