import Packing.CountB

/-! # Upper bound for the number of kept half-edges of one colour class -/

open Finset

namespace Packing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The refinement sequence of the colour classes as an abstract refinement sequence. -/
noncomputable def hier (hV : 2 ≤ Fintype.card V) (H : ℕ → SimpleGraph V) (l : ℕ) : Hier V where
  P := fam H l
  zero := rfl
  forest := fam_forest hV H l
  refine := fam_refine H l

theorem cnt_iso_self {F : Finset (Finset V)} {A : Finset V} (h : A ∈ F) : iso F A = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  simp only [iso, inside, Finset.mem_filter] at hx
  exact hx.2 A ⟨h, Finset.Subset.refl _⟩ hx.1

/-- A token makes its vertex drop inside the token set. -/
theorem cnt_tok_drop (hV : 2 ≤ Fintype.card V) (H : ℕ → SimpleGraph V) {l j N i : ℕ} (hi : i < N) {A : Finset V}
    (hA : A ∈ cfam H l j i) {x : V} (hx : x ∈ iso (cfam H l j (i + 1)) A) : (hier hV H l).Drops N A x := by
  by_cases h : j < cls H l (fam H l (i + 1)) ∨ cls H l (fam H l i) = j
  · obtain ⟨a, ha, h1, _⟩ := cfam_eq H l j i
    rw [cfam, ite_eq_left h] at hx
    rw [h1] at hA
    have := (hier hV H l).cnt_drop (i - a) a A hA x (by
      rw [show a + (i - a) + 1 = i + 1 by omega]; exact hx)
    obtain ⟨i', hi', A', hA', hs, hx'⟩ := this
    exact ⟨i', by omega, A', hA', hs, hx'⟩
  · rw [cfam, ite_eq_right h, cnt_iso_self hA] at hx
    simp at hx

theorem cnt_drops_mono {T : Hier V} {N : ℕ} {X Y : Finset V} (h : X ⊆ Y) {x : V} (hx : T.Drops N X x) : T.Drops N Y x := by
  obtain ⟨i, hi, A, hA, hs, h'⟩ := hx
  exact ⟨i, hi, A, hA, hs.trans h, h'⟩

theorem cnt_mem_opairs {M : SimpleGraph V} {A : Finset V} {e : V × V} :
    e ∈ opairs M A ↔ (e.1 ∈ A ∧ e.2 ∈ A) ∧ M.Adj e.1 e.2 := by
  simp [opairs]

open Classical in
theorem cnt_fst (M : SimpleGraph V) {A σ : Finset V} (h : σ ⊆ A) :
    ((opairs M A).filter fun e => e.1 ∈ σ).card = ∑ x ∈ σ, degIn M A x := by
  have : ((opairs M A).filter fun e => e.1 ∈ σ) = (σ ×ˢ A).filter fun e => M.Adj e.1 e.2 := by
    ext e
    simp only [Finset.mem_filter, cnt_mem_opairs, Finset.mem_product]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h3, h1.2⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h h1, h2⟩, h3⟩, h1⟩
  rw [this, Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [degIn, Finset.card_filter]

open Classical in
theorem cnt_snd (M : SimpleGraph V) {A σ : Finset V} (h : σ ⊆ A) :
    ((opairs M A).filter fun e => e.2 ∈ σ).card = ∑ x ∈ σ, degIn M A x := by
  rw [← cnt_fst M h]
  apply Finset.card_bij (fun e _ => (e.2, e.1))
  · intro e he
    simp only [Finset.mem_filter, cnt_mem_opairs] at he ⊢
    exact ⟨⟨⟨he.1.1.2, he.1.1.1⟩, he.1.2.symm⟩, he.2⟩
  · intro e _ e' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro e he
    simp only [Finset.mem_filter, cnt_mem_opairs] at he
    exact ⟨(e.2, e.1), by
      simp only [Finset.mem_filter, cnt_mem_opairs]
      exact ⟨⟨⟨he.1.1.2, he.1.1.1⟩, he.1.2.symm⟩, he.2⟩, rfl⟩

open Classical in
/-- conflicting ordered pairs -/
noncomputable def cntCf (G : SimpleGraph V) (T : Hier V) (N : ℕ) (S : Finset (V × Finset V)) : Finset (V × V) :=
  univ.filter fun e => G.Adj e.1 e.2 ∧ ∃ s ∈ S, s.1 = e.2 ∧ T.Drops N s.2 e.1

theorem cntCf_card (G : SimpleGraph V) (T : Hier V) (N : ℕ) (S : Finset (V × Finset V))
    (hS : ∀ s ∈ S, ∃ i < N, s.2 ∈ T.P (i + 1)) :
    (cntCf G T N S).card + 2 * S.card ≤ 2 * ∑ s ∈ S, T.rho N s.2 := by
  classical
  have h1 : cntCf G T N S ⊆ S.biUnion fun s => (univ.filter (T.Drops N s.2)).image fun v => (v, s.1) := by
    intro e he
    simp only [cntCf, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨_, s, hs, h2, h3⟩ := he
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨s, hs, e.1, h3, by rw [h2]⟩
  have h2 : ∑ s ∈ S, (((univ.filter (T.Drops N s.2)).image fun v => (v, s.1)).card + 2) ≤ ∑ s ∈ S, 2 * T.rho N s.2 := by
    apply Finset.sum_le_sum
    intro s hs
    obtain ⟨i, hi, h4⟩ := hS s hs
    have h5 := T.drops_card N (i := i + 1) hi h4
    have h6 := Finset.card_image_le (s := univ.filter (T.Drops N s.2)) (f := fun v => (v, s.1))
    omega
  have h3 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at h2
  omega

open Classical in
/-- the excluding tokens at `A` -/
noncomputable def cntτ (I : Finset V) (S : Finset (V × Finset V)) (F : Finset (Finset V)) (A : Finset V) : Finset V :=
  (iso F A).filter fun x => x ∉ I ∨ ∃ s ∈ S, s.1 = x ∧ A ⊆ s.2

open Classical in
/-- kept pairs of one member versus excluded ones -/
theorem cnt_member_kept (hV : 2 ≤ Fintype.card V) (G : SimpleGraph V) {l : ℕ} (χ : Sym2 V → Fin l)
    {j N i : ℕ} (hi : i < N) (S : Finset (V × Finset V)) (K : Finset (Finset V))
    {A : Finset V} (hA : A ∈ cfam (col G χ) l j i) :
    (((kept G K ((hier hV (col G χ) l).R N) S).filter fun e => (col G χ j).Adj e.1 e.2).filter
        fun e => (e.1 ∈ A ∧ e.2 ∈ A) ∧ ¬ cntCov (cfam (col G χ) l j (i + 1)) e).card
      + ∑ x ∈ cntτ ((hier hV (col G χ) l).I N) S (cfam (col G χ) l j (i + 1)) A,
          degIn (cntM (col G χ j) (cfam (col G χ) l j (i + 1))) A x
      ≤ (opairs (cntM (col G χ j) (cfam (col G χ) l j (i + 1))) A).card
        + (((cntCf G (hier hV (col G χ) l) N S).filter fun e => (col G χ j).Adj e.1 e.2).filter
        fun e => (e.1 ∈ A ∧ e.2 ∈ A) ∧ ¬ cntCov (cfam (col G χ) l j (i + 1)) e).card := by
  set T := hier hV (col G χ) l with hT
  set F := cfam (col G χ) l j (i + 1) with hF
  set M := cntM (col G χ j) F with hM
  set τ := cntτ (T.I N) S F A with hτ
  have hτA : τ ⊆ A := fun x hx => (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
  set O := opairs M A with hO
  have e1 := cnt_fst M (A := A) (σ := τ.filter (· ∉ T.I N)) ((Finset.filter_subset _ _).trans hτA)
  have e2 := cnt_snd M (A := A) (σ := τ.filter (¬ · ∉ T.I N)) ((Finset.filter_subset _ _).trans hτA)
  have e3 := Finset.sum_filter_add_sum_filter_not τ (· ∉ T.I N) (degIn M A)
  have e4 := Finset.card_union_add_card_inter (O.filter fun e => e.1 ∈ τ.filter (· ∉ T.I N))
    (O.filter fun e => e.2 ∈ τ.filter (¬ · ∉ T.I N))
  set E1 := O.filter fun e => e.1 ∈ τ.filter (· ∉ T.I N) with hE1
  set E2 := O.filter fun e => e.2 ∈ τ.filter (¬ · ∉ T.I N) with hE2
  set Xf := ((kept G K (T.R N) S).filter fun e => (col G χ j).Adj e.1 e.2).filter
        fun e => (e.1 ∈ A ∧ e.2 ∈ A) ∧ ¬ cntCov F e with hXf
  set Cf := ((cntCf G T N S).filter fun e => (col G χ j).Adj e.1 e.2).filter
        fun e => (e.1 ∈ A ∧ e.2 ∈ A) ∧ ¬ cntCov F e with hCf
  have hdrop : ∀ x ∈ τ, T.Drops N A x := fun x hx => cnt_tok_drop hV _ hi hA (Finset.mem_filter.1 hx).1
  have h1 : E1 ∩ E2 ⊆ Cf := by
    intro e he
    simp only [hE1, hE2, Finset.mem_inter, Finset.mem_filter, not_not, hO, cnt_mem_opairs] at he
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, _, h5, h6⟩ := he
    simp only [hCf, cntCf, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨⟨h2.1.1, ?_⟩, h2.1⟩, h1, h2.2⟩
    rcases (Finset.mem_filter.1 h5).2 with h7 | ⟨s, hs, h7, h8⟩
    · exact absurd h6 h7
    · exact ⟨s, hs, h7, cnt_drops_mono h8 (hdrop _ h3)⟩
  have h2 : Xf ∪ (E1 ∪ E2) ⊆ O := by
    intro e he
    rw [Finset.mem_union, Finset.mem_union] at he
    rcases he with he | he | he
    · rw [hXf, Finset.mem_filter, Finset.mem_filter] at he
      exact cnt_mem_opairs.2 ⟨he.2.1, he.1.2, he.2.2⟩
    · exact (Finset.mem_filter.1 he).1
    · exact (Finset.mem_filter.1 he).1
  have h3 : Disjoint Xf (E1 ∪ E2) := by
    rw [Finset.disjoint_left]
    intro e he he'
    rw [hXf, Finset.mem_filter, Finset.mem_filter, kept, Finset.mem_filter] at he
    obtain ⟨⟨⟨_, h4, h5⟩, _⟩, h6, _⟩ := he
    rw [Finset.mem_union] at he'
    rcases he' with he' | he'
    · rw [hE1, Finset.mem_filter, Finset.mem_filter] at he'
      apply h4
      rw [Hier.R, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, he'.2.2, Or.inr (cnt_drops_mono (Finset.subset_univ _) (hdrop _ he'.2.1))⟩
    · rw [hE2, Finset.mem_filter, Finset.mem_filter, not_not] at he'
      rcases (Finset.mem_filter.1 he'.2.1).2 with h7 | ⟨s, hs, h7, h8⟩
      · exact h7 he'.2.2
      · exact h5 ⟨s, hs, h7, h8 h6.1⟩
  have h4 := Finset.card_le_card h2
  rw [Finset.card_union_of_disjoint h3] at h4
  have h5 := Finset.card_le_card h1
  omega

open Classical in
/-- one level -/
theorem cnt_level (hV : 2 ≤ Fintype.card V) (G : SimpleGraph V) {l : ℕ} (χ : Sym2 V → Fin l) (hχ : Best G χ)
    {j N i : ℕ} (hj : j < l) (hi : i < N) (S : Finset (V × Finset V)) (K : Finset (Finset V)) :
    (∑ A ∈ cfam (col G χ) l j i,
      ((((kept G K ((hier hV (col G χ) l).R N) S).filter fun e => (col G χ j).Adj e.1 e.2).filter
        fun e => (e.1 ∈ A ∧ e.2 ∈ A) ∧ ¬ cntCov (cfam (col G χ) l j (i + 1)) e).card : ℤ))
      + 2 * ∑ A ∈ cfam (col G χ) l j i, ((cntτ ((hier hV (col G χ) l).I N) S (cfam (col G χ) l j (i + 1)) A).card : ℤ)
      ≤ 2 * ∑ A ∈ cfam (col G χ) l j i, (pot (cfam (col G χ) l j (i + 1)) A - 2)
        + (cntg (col G χ) l j i - cntg (col G χ) l j (i + 1))
        + ∑ A ∈ cfam (col G χ) l j i, ((((cntCf G (hier hV (col G χ) l) N S).filter fun e => (col G χ j).Adj e.1 e.2).filter
        fun e => (e.1 ∈ A ∧ e.2 ∈ A) ∧ ¬ cntCov (cfam (col G χ) l j (i + 1)) e).card : ℤ) := by
  by_cases h : j < cls (col G χ) l (fam (col G χ) l (i + 1)) ∨ cls (col G χ) l (fam (col G χ) l i) = j
  · have h1 : ∑ A ∈ cfam (col G χ) l j i, (if Good (col G χ j) A then (0 : ℤ) else 4)
        ≤ cntg (col G χ) l j i - cntg (col G χ) l j (i + 1) := by
      have h2 : cntg (col G χ) l j (i + 1) = 0 := by
        unfold cntg
        rw [ite_eq_left]
        rw [cfam, ite_eq_left h]
        exact cfam_good hj h
      rw [h2, sub_zero]
      unfold cntg
      split_ifs with h3
      · apply le_of_eq
        apply Finset.sum_eq_zero
        intro A hA
        rw [ite_eq_left (h3 A hA)]
      · rcases cfam_good_or (H := col G χ) hj i with h4 | h4
        · rw [h4, Finset.sum_singleton]
          split_ifs <;> norm_num
        · exact absurd h4 h3
    refine le_trans ?_ (add_le_add_left (add_le_add_right h1 _) _)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro A hA
    have h5 := cnt_member hV G χ hχ hj i h hA (cntτ ((hier hV (col G χ) l).I N) S (cfam (col G χ) l j (i + 1)) A)
      (Finset.filter_subset _ _)
    have h6 := cnt_member_kept hV G χ hi S K hA
    zify at h6
    linarith
  · have hF : cfam (col G χ) l j (i + 1) = cfam (col G χ) l j i := by rw [cfam, ite_eq_right h]
    have hg : cntg (col G χ) l j (i + 1) = cntg (col G χ) l j i := by unfold cntg; rw [hF]
    rw [hg, hF, sub_self, add_zero, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro A hA
    have h1 : cntτ ((hier hV (col G χ) l).I N) S (cfam (col G χ) l j i) A = ∅ := by
      unfold cntτ; rw [cnt_iso_self hA]; simp
    have h2 : 2 ≤ pot (cfam (col G χ) l j i) A := by
      obtain ⟨u, _, hu, _⟩ := (chier hV (col G χ) l j).cnt_two hA
      exact two_le_pot ((chier hV (col G χ) l j).forest i) ⟨u, hu⟩
    rw [h1, Finset.card_empty, Finset.filter_eq_empty_iff.2, Finset.card_empty]
    · push_cast
      have : (0 : ℤ) ≤ ((((cntCf G (hier hV (col G χ) l) N S).filter fun e => (col G χ j).Adj e.1 e.2).filter
        fun e => (e.1 ∈ A ∧ e.2 ∈ A) ∧ ¬ cntCov (cfam (col G χ) l j i) e).card : ℤ) := by positivity
      linarith
    · intro e _ h3
      exact h3.2 ⟨A, hA, h3.1⟩

open Classical in
/-- tokens that exclude nothing -/
theorem cnt_free (hV : 2 ≤ Fintype.card V) (H : ℕ → SimpleGraph V) {l j N b : ℕ} (I : Finset V)
    (S : Finset (V × Finset V))
    (hB : ∀ Tk : Finset (V × Finset V),
        (∀ t ∈ Tk, t.1 ∈ I ∧ t.1 ∈ t.2 ∧ ∃ a ≤ N, t.2 ∈ fam H l a) →
        (∀ t ∈ Tk, ∀ t' ∈ Tk, t ≠ t' → t.1 = t'.1 → ¬ t.2 ⊆ t'.2) →
        ∀ U ⊆ Tk, (∀ t ∈ U, ¬ ∃ s ∈ S, s.1 = t.1 ∧ t.2 ⊆ s.2) → U.card ≤ b) :
    ∑ i ∈ range N, ∑ A ∈ cfam H l j i, (iso (cfam H l j (i + 1)) A).card ≤
      ∑ i ∈ range N, ∑ A ∈ cfam H l j i, (cntτ I S (cfam H l j (i + 1)) A).card + b := by
  let T := chier hV H l j
  let W : Finset (Σ _ : ℕ, Σ _ : Finset V, V) := (range N).sigma fun i => (cfam H l j i).sigma fun A =>
    (iso (cfam H l j (i + 1)) A).filter fun x => ¬ (x ∉ I ∨ ∃ s ∈ S, s.1 = x ∧ A ⊆ s.2)
  let f : (Σ _ : ℕ, Σ _ : Finset V, V) → V × Finset V := fun w => (w.2.2, w.2.1)
  have hW : ∀ w ∈ W, w.1 < N ∧ w.2.1 ∈ T.P w.1 ∧ w.2.2 ∈ iso (T.P (w.1 + 1)) w.2.1 ∧ w.2.2 ∈ I ∧
      ¬ ∃ s ∈ S, s.1 = w.2.2 ∧ w.2.1 ⊆ s.2 := by
    intro w hw
    simp only [W, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, not_or, not_not] at hw
    exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2⟩
  have hkey : ∀ w ∈ W, ∀ w' ∈ W, w.2.2 = w'.2.2 → w.2.1 ⊆ w'.2.1 → w = w' := by
    rintro ⟨i, A, x⟩ hw ⟨i', A', x'⟩ hw' h1 h2
    obtain ⟨_, a1, a2, _⟩ := hW _ hw
    obtain ⟨_, b1, b2, _⟩ := hW _ hw'
    simp only at h1 h2 a1 a2 b1 b2
    subst h1
    obtain ⟨rfl, rfl⟩ := T.cnt_token_eq a1 b1 a2 b2 h2
    rfl
  have h1 : W.card ≤ b := by
    rw [← Finset.card_image_of_injOn (s := W) (f := f)]
    · refine hB (W.image f) ?_ ?_ _ (Finset.Subset.refl _) ?_
      · intro t ht
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ht
        obtain ⟨a0, a1, a2, a3, _⟩ := hW _ hw
        obtain ⟨a, ha, h2, _⟩ := cfam_eq H l j w.1
        refine ⟨a3, (Finset.mem_filter.1 a2).1, a, by omega, ?_⟩
        rw [← h2]; exact a1
      · intro t ht t' ht' hne h3 h4
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ht
        obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 ht'
        exact hne (by rw [hkey w hw w' hw' h3 h4])
      · intro t ht
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ht
        exact (hW _ hw).2.2.2.2
    · intro w hw w' hw' h
      simp only [f, Prod.mk.injEq] at h
      exact hkey w hw w' hw' h.1 (h.2 ▸ Finset.Subset.refl _)
  have h2 : W.card = ∑ i ∈ range N, ∑ A ∈ cfam H l j i,
      ((iso (cfam H l j (i + 1)) A).filter fun x => ¬ (x ∉ I ∨ ∃ s ∈ S, s.1 = x ∧ A ⊆ s.2)).card := by
    simp only [W, Finset.card_sigma]
  have h3 : ∑ i ∈ range N, ∑ A ∈ cfam H l j i, (iso (cfam H l j (i + 1)) A).card =
      ∑ i ∈ range N, ∑ A ∈ cfam H l j i, (cntτ I S (cfam H l j (i + 1)) A).card + W.card := by
    rw [h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A _
    exact (Finset.card_filter_add_card_filter_not _).symm
  omega

open Classical in
/-- **One class.** -/
theorem cnt_class (hV : 2 ≤ Fintype.card V) (G : SimpleGraph V) {l : ℕ} (χ : Sym2 V → Fin l) (hχ : Best G χ)
    {j b : ℕ} (hj : j < l) (S : Finset (V × Finset V))
    (hB : ∀ Tk : Finset (V × Finset V),
        (∀ t ∈ Tk, t.1 ∈ (hier hV (col G χ) l).I (len V) ∧ t.1 ∈ t.2 ∧ ∃ a ≤ len V, t.2 ∈ fam (col G χ) l a) →
        (∀ t ∈ Tk, ∀ t' ∈ Tk, t ≠ t' → t.1 = t'.1 → ¬ t.2 ⊆ t'.2) →
        ∀ U ⊆ Tk, (∀ t ∈ U, ¬ ∃ s ∈ S, s.1 = t.1 ∧ t.2 ⊆ s.2) →
          U.card ≤ ((hier hV (col G χ) l).I (len V)).card + b) :
    ((kept G (chunks (col G χ) l) ((hier hV (col G χ) l).R (len V)) S).filter fun e => (col G χ j).Adj e.1 e.2).card
      ≤ 4 * (hier hV (col G χ) l).rho (len V) univ + 2 * b
        + ((cntCf G (hier hV (col G χ) l) (len V) S).filter fun e => (col G χ j).Adj e.1 e.2).card := by
  set N := len V with hN
  set T := hier hV (col G χ) l with hT
  set C := cfam (col G χ) l j with hC
  set X := (kept G (chunks (col G χ) l) (T.R N) S).filter fun e => (col G χ j).Adj e.1 e.2 with hX
  set Cf := (cntCf G T N S).filter fun e => (col G χ j).Adj e.1 e.2 with hCf
  have hCN : C N = chunks (col G χ) l := cfam_len hV _ hj
  -- sum over the levels
  have h1 := Finset.sum_le_sum fun i (hi : i ∈ range N) =>
    cnt_level hV G χ hχ hj (Finset.mem_range.1 hi) S (chunks (col G χ) l)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  rw [Finset.sum_range_sub'] at h1
  have h2 := (chier hV (col G χ) l j).cnt_split X (fun e he => (Finset.mem_filter.1 he).2.ne) N
  have h3 := (chier hV (col G χ) l j).cnt_split Cf (fun e he => (Finset.mem_filter.1 he).2.ne) N
  have h4 := cnt_free hV (col G χ) (j := j) (N := N) (T.I N) S hB
  have h5 : ∑ i ∈ range N, ∑ A ∈ C i, (pot (C (i + 1)) A - 2) =
      ∑ D ∈ C N, (2 - (D.card : ℤ)) - ∑ D ∈ C 0, (2 - (D.card : ℤ))
        + ∑ i ∈ range N, ∑ A ∈ C i, ((iso (C (i + 1)) A).card : ℤ) := by
    rw [← Finset.sum_range_sub (fun i => ∑ D ∈ C i, (2 - (D.card : ℤ))), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (chier hV (col G χ) l j).cnt_tele i
  have h6 : X.filter (fun e => ¬ cntCov ((chier hV (col G χ) l j).P N) e) = X := by
    rw [Finset.filter_eq_self]
    intro e he
    rw [hX, Finset.mem_filter, kept, Finset.mem_filter, Eo, Finset.mem_filter] at he
    have := he.1.1.2.2
    change ¬ cntCov (C N) e
    rw [hCN]; exact this
  rw [h6] at h2
  have h7 := Finset.card_filter_le Cf (fun e => ¬ cntCov ((chier hV (col G χ) l j).P N) e)
  have h8 : cntg (col G χ) l j 0 ≤ 4 := by unfold cntg; split_ifs <;> norm_num
  have h9 : 0 ≤ cntg (col G χ) l j N := by unfold cntg; split_ifs <;> norm_num
  have h10 : ∑ D ∈ C 0, (2 - (D.card : ℤ)) = 2 - (Fintype.card V : ℤ) := by
    simp [hC, cfam]
  have h11 : ∑ D ∈ C N, (2 - (D.card : ℤ)) = 2 * (chunks (col G χ) l).card - ∑ D ∈ chunks (col G χ) l, (D.card : ℤ) := by
    rw [hCN, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hins : inside (chunks (col G χ) l) univ = chunks (col G χ) l := by
    unfold inside; rw [Finset.filter_eq_self]; intro D _; exact Finset.subset_univ _
  have h12 : T.rho N univ = (chunks (col G χ) l).card + (T.I N).card := by
    change (inside (chunks (col G χ) l) univ).card + _ = _
    rw [hins]; rfl
  have h13 : Fintype.card V ≤ ∑ D ∈ chunks (col G χ) l, D.card + (T.I N).card := by
    have : (univ : Finset V) ⊆ (chunks (col G χ) l).biUnion id ∪ T.I N := by
      intro x _
      by_cases hx : ∃ D ∈ chunks (col G χ) l, x ∈ D
      · obtain ⟨D, hD, hx⟩ := hx
        exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨D, hD, hx⟩)
      · apply Finset.mem_union_right
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun D hD hxD => hx ⟨D, (Finset.mem_filter.1 hD).1, hxD⟩⟩
    have h := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    have h' := Finset.card_biUnion_le (s := chunks (col G χ) l) (t := id)
    rw [Finset.card_univ] at h
    simp only [id] at h'
    omega
  change X.card = ∑ i ∈ range N, ∑ A ∈ C i, _ at h2
  change _ = ∑ i ∈ range N, ∑ A ∈ C i, _ at h3
  change ∑ i ∈ range N, ∑ A ∈ C i, (iso (C (i + 1)) A).card ≤ _ at h4
  zify at h2 h3 h4 h7 h12 h13 ⊢
  change (X.card : ℤ) = ∑ i ∈ range N, ∑ A ∈ C i, _ at h2
  rw [h12]
  rw [h5, h10, h11] at h1
  have a1 : (X.card : ℤ) + 2 * ∑ i ∈ range N, ∑ A ∈ C i, ((cntτ (T.I N) S (C (i + 1)) A).card : ℤ) ≤
     2 * (2 * ((chunks (col G χ) l).card : ℤ) - ∑ D ∈ chunks (col G χ) l, (D.card : ℤ) - (2 - (Fintype.card V : ℤ)) +
        ∑ i ∈ range N, ∑ A ∈ C i, ((iso (C (i + 1)) A).card : ℤ)) + (cntg (col G χ) l j 0 - cntg (col G χ) l j N)
      + ((Cf.filter (fun e => ¬ cntCov ((chier hV (col G χ) l j).P N) e)).card : ℤ) := by
    rw [h2, h3]; exact h1
  linarith

end Packing
