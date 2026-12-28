import Packing.CountA

/-! # The stages of one colour class -/

open Finset

namespace Packing

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cnt_good_congr {H Q : SimpleGraph V} {X : Finset V} (h : Good H X)
    (hQ : ∀ u ∈ X, ∀ v ∈ X, H.Adj u v → Q.Adj u v) : Good Q X := by
  refine ⟨h.1, fun A B hA hB hd hs hc => ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := h.2 A B hA hB hd hs hc
  exact ⟨a, ha, b, hb, hQ a (hs (Finset.mem_union_left _ ha)) b (hs (Finset.mem_union_right _ hb)) hab⟩

/-- `cfam` at level `i` is a `fam a`, and since `a` the class `j` had no reason to jump. -/
theorem cfam_eq (H : ℕ → SimpleGraph V) (l j i : ℕ) :
    ∃ a ≤ i, cfam H l j i = fam H l a ∧
      (∀ i', a < i' → i' ≤ i → cls H l (fam H l i') ≤ j ∧ cls H l (fam H l (i' - 1)) ≠ j) ∧
      (a = 0 ∨ j < cls H l (fam H l a) ∨ cls H l (fam H l (a - 1)) = j) := by
  induction i with
  | zero => exact ⟨0, le_rfl, rfl, fun i' h1 h2 => by omega, Or.inl rfl⟩
  | succ i ih =>
    by_cases h : j < cls H l (fam H l (i + 1)) ∨ cls H l (fam H l i) = j
    · exact ⟨i + 1, le_rfl, by rw [cfam, ite_eq_left h], fun i' h1 h2 => by omega, Or.inr h⟩
    · obtain ⟨a, ha, h1, h2, h3⟩ := ih
      refine ⟨a, by omega, by rw [cfam, ite_eq_right h, h1], fun i' h4 h5 => ?_, h3⟩
      rcases Nat.lt_or_ge i i' with h6 | h6
      · obtain rfl : i' = i + 1 := by omega
        push Not at h
        exact h
      · exact h2 i' h4 h6

/-- The sequence of class `j` as an abstract refinement sequence. -/
noncomputable def chier (hV : 2 ≤ Fintype.card V) (H : ℕ → SimpleGraph V) (l j : ℕ) : Hier V where
  P := cfam H l j
  zero := rfl
  forest i := by
    obtain ⟨a, _, h, _⟩ := cfam_eq H l j i
    rw [h]; exact fam_forest hV H l a
  refine i := by
    intro D hD
    rw [cfam] at hD
    split_ifs at hD with h
    · obtain ⟨a, ha, h', _⟩ := cfam_eq H l j i
      rw [h']
      exact fam_refine_le H l (by omega) D hD
    · exact ⟨D, hD, Finset.Subset.refl _⟩

theorem cfam_len (hV : 2 ≤ Fintype.card V) (H : ℕ → SimpleGraph V) {l j : ℕ} (hj : j < l) :
    cfam H l j (len V) = chunks H l := by
  have : 0 < len V := by unfold len; positivity
  obtain ⟨n, hn⟩ : ∃ n, len V = n + 1 := ⟨len V - 1, by omega⟩
  rw [chunks, hn, cfam, ite_eq_left]
  left
  rw [← hn, cls_len hV]; exact hj

/-- after the first jump class `j` is good everywhere -/
theorem cfam_good {H : ℕ → SimpleGraph V} {l j : ℕ} (hj : j < l) {i : ℕ}
    (h : j < cls H l (fam H l (i + 1)) ∨ cls H l (fam H l i) = j) :
    ∀ A ∈ fam H l (i + 1), Good (H j) A := by
  intro A hA
  rcases h with h | h
  · exact good_of_lt_cls h hA
  · exact good_step hj h A hA

theorem cfam_good_or {H : ℕ → SimpleGraph V} {l j : ℕ} (hj : j < l) (i : ℕ) :
    cfam H l j i = {univ} ∨ ∀ A ∈ cfam H l j i, Good (H j) A := by
  induction i with
  | zero => left; rfl
  | succ i ih =>
    rw [cfam]
    split_ifs with h
    · exact Or.inr (cfam_good hj h)
    · exact ih

/-- `H_j`-edges in no member of `F` -/
def cntM (H : SimpleGraph V) (F : Finset (Finset V)) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ ¬ cntCov F (u, v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun ⟨D, hD, h1, h2⟩ => h.2 ⟨D, hD, h2, h1⟩⟩⟩
  loopless := ⟨fun u h => H.loopless.irrefl u h.1⟩

/-- `H_j`-edges inside a member of `F` -/
def cntQ (H : SimpleGraph V) (F : Finset (Finset V)) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ cntCov F (u, v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by obtain ⟨D, hD, h1, h2⟩ := h.2; exact ⟨D, hD, h2, h1⟩⟩⟩
  loopless := ⟨fun u h => H.loopless.irrefl u h.1⟩

/-- **Stage lemma.** -/
theorem cnt_critical (hV : 2 ≤ Fintype.card V) (G : SimpleGraph V) {l : ℕ} (χ : Sym2 V → Fin l) (hχ : Best G χ)
    {j : ℕ} (hj : j < l) (i : ℕ) {A : Finset V} (hA : A ∈ cfam (col G χ) l j i) :
    Critical (cntQ (col G χ j) (cfam (col G χ) l j (i + 1))) (cntM (col G χ j) (cfam (col G χ) l j (i + 1))) A := by
  intro u hu v hv huv Z hZ huZ hvZ hgood
  by_cases h : j < cls (col G χ) l (fam (col G χ) l (i + 1)) ∨ cls (col G χ) l (fam (col G χ) l i) = j
  swap
  · refine huv.2 ⟨A, ?_, hu, hv⟩
    rw [cfam, ite_eq_right h]; exact hA
  have hF : cfam (col G χ) l j (i + 1) = fam (col G χ) l (i + 1) := by rw [cfam, ite_eq_left h]
  rw [hF] at huv hgood
  obtain ⟨a, ha, hCa, hc, _⟩ := cfam_eq (col G χ) l j i
  rw [hCa] at hA
  -- the largest level at which `u`, `v` are together
  have hex : ∃ m, m ≤ i ∧ a ≤ m ∧ (cntCov (fam (col G χ) l m) (u, v)) ∧ ¬ cntCov (fam (col G χ) l (m + 1)) (u, v) := by
    by_contra hno
    push Not at hno
    have : ∀ n, a + n ≤ i + 1 → cntCov (fam (col G χ) l (a + n)) (u, v) := by
      intro n
      induction n with
      | zero => intro _; exact ⟨A, hA, hu, hv⟩
      | succ n ih => intro hn; exact hno (a + n) (by omega) (by omega) (ih (by omega))
    have h2 := this (i + 1 - a) (by omega)
    rw [show a + (i + 1 - a) = i + 1 by omega] at h2
    exact huv.2 h2
  obtain ⟨m, hmi, ham, hin, hout⟩ := hex
  refine exchange hV G χ hχ huv.1 ham hin hout hA hu hv ?_ hZ huZ hvZ ?_
  · intro i' h1 h2
    refine lt_of_le_of_ne (hc i' h1 (by omega)).1 ?_
    intro heq
    rcases Nat.lt_or_ge i' i with h3 | h3
    · exact (hc (i' + 1) (by omega) (by omega)).2 heq
    · obtain rfl : i' = i := by omega
      obtain rfl : m = i' := by omega
      obtain ⟨X, hX, h4, h5⟩ := hin
      obtain ⟨Z', hZ', h6⟩ := exists_block (X := X) (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h4
        · exact h5) (good_pair huv.1)
      refine hout ⟨Z', ?_, h6 (by simp), h6 (by simp)⟩
      rw [fam, step, ite_eq_left (by omega), heq]
      exact Finset.mem_biUnion.2 ⟨X, hX, hZ'⟩
  · refine hgood.mono ?_
    intro x y hxy
    rw [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj] at hxy
    rw [SimpleGraph.deleteEdges_adj]
    rcases hxy with h1 | h1
    · refine ⟨h1.1, fun h2 => huv.2 ?_⟩
      obtain ⟨D, hD, h3, h4⟩ := h1.2
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at h2
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨D, hD, h3, h4⟩
      · exact ⟨D, hD, h4, h3⟩
    · exact ⟨h1.1.1, h1.2⟩

theorem cnt_blocks (hV : 2 ≤ Fintype.card V) (H : ℕ → SimpleGraph V) {l j : ℕ} (hj : j < l) (i : ℕ)
    (h : j < cls H l (fam H l (i + 1)) ∨ cls H l (fam H l i) = j) {A : Finset V} (hA : A ∈ cfam H l j i) :
    blocks (cntQ (H j) (cfam H l j (i + 1))) A = inside (cfam H l j (i + 1)) A := by
  have hF : cfam H l j (i + 1) = fam H l (i + 1) := by rw [cfam, ite_eq_left h]
  apply blocks_eq_inside ((chier hV H l j).forest (i + 1))
  · intro u v huv; exact huv.2
  · intro D hD
    have hD' := hD
    simp only [chier] at hD'
    rw [hF] at hD'
    exact cnt_good_congr (cfam_good hj h D hD') fun u hu v hv huv => ⟨huv, D, hD, hu, hv⟩
  · intro D hD h2
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 h2
    rw [Finset.mem_inter] at hu hv
    exact (chier hV H l j).cnt_sub (Nat.le_succ i) hA hD huv hu.2 hv.2 hu.1 hv.1

/-- an isolated vertex keeps all its edges inside `A` -/
theorem cnt_iso_adj (T : Hier V) {H : SimpleGraph V} {i : ℕ} {A : Finset V} (hA : A ∈ T.P i) {x : V}
    (hx : x ∈ iso (T.P (i + 1)) A) {y : V} (hy : y ∈ A) (h : H.Adj x y) : (cntM H (T.P (i + 1))).Adj x y := by
  refine ⟨h, fun ⟨D, hD, h1, h2⟩ => ?_⟩
  simp only [iso, inside, Finset.mem_filter] at hx
  exact hx.2 D ⟨hD, T.cnt_sub (Nat.le_succ i) hA hD h.ne hx.1 hy h1 h2⟩ h1

theorem cnt_opairs (M : SimpleGraph V) (A : Finset V) : (opairs M A).card = ∑ x ∈ A, degIn M A x := by
  classical
  unfold opairs degIn
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.card_filter]

/-- `4` while class `j` is not good on `{univ}` -/
noncomputable def cntg (H : ℕ → SimpleGraph V) (l j i : ℕ) : ℤ :=
  open Classical in if ∀ A ∈ cfam H l j i, Good (H j) A then 0 else 4

/-- **Inequality for one member** at a jump. -/
theorem cnt_member (hV : 2 ≤ Fintype.card V) (G : SimpleGraph V) {l : ℕ} (χ : Sym2 V → Fin l) (hχ : Best G χ)
    {j : ℕ} (hj : j < l) (i : ℕ)
    (h : j < cls (col G χ) l (fam (col G χ) l (i + 1)) ∨ cls (col G χ) l (fam (col G χ) l i) = j)
    {A : Finset V} (hA : A ∈ cfam (col G χ) l j i) (τ : Finset V)
    (hτ : τ ⊆ iso (cfam (col G χ) l j (i + 1)) A) :
    ((opairs (cntM (col G χ j) (cfam (col G χ) l j (i + 1))) A).card : ℤ)
      - ∑ x ∈ τ, (degIn (cntM (col G χ j) (cfam (col G χ) l j (i + 1))) A x : ℤ) + 2 * τ.card
      ≤ 2 * (pot (cfam (col G χ) l j (i + 1)) A - 2) +
        (open Classical in if Good (col G χ j) A then 0 else 4) := by
  have hcr := cnt_critical hV G χ hχ hj i hA
  have hbl := cnt_blocks hV (col G χ) hj i h hA
  have hne : A.Nonempty := by
    obtain ⟨u, _, hu, _⟩ := (chier hV (col G χ) l j).cnt_two hA
    exact ⟨u, hu⟩
  have hiso : iso (inside (cfam (col G χ) l j (i + 1)) A) A = iso (cfam (col G χ) l j (i + 1)) A := by
    unfold iso inside
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun D hD => h2 D ⟨hD, hD.2⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun D hD => h2 D hD.1⟩
  have hins : inside (inside (cfam (col G χ) l j (i + 1)) A) A = inside (cfam (col G χ) l j (i + 1)) A := by
    unfold inside; ext D; simp only [Finset.mem_filter]; tauto
  have hpot : pot (inside (cfam (col G χ) l j (i + 1)) A) A = pot (cfam (col G χ) l j (i + 1)) A := by
    simp only [pot, pieces, hins, hiso]
  split_ifs with hg
  · have h1 := critical_bound _ _ hne hcr
    rw [hbl, hpot] at h1
    have hdeg : ∀ x ∈ τ, degIn (col G χ j) A x ≤ degIn (cntM (col G χ j) (cfam (col G χ) l j (i + 1))) A x := by
      intro x hx
      classical
      unfold degIn
      apply Finset.card_le_card
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, cnt_iso_adj (chier hV (col G χ) l j) hA (hτ hx) hy.1 hy.2⟩
    rcases Nat.lt_or_ge 2 A.card with h3 | h3
    · have h2 : (2 * τ.card : ℤ) ≤ ∑ x ∈ τ, (degIn (cntM (col G χ j) (cfam (col G χ) l j (i + 1))) A x : ℤ) := by
        rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro x hx
        have hxA : x ∈ A := (Finset.mem_filter.1 (hτ hx)).1
        exact_mod_cast (hg.two_le_degIn h3 hxA).trans (hdeg x hx)
      linarith
    · rcases τ.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp only [Finset.sum_empty, Finset.card_empty]
        push_cast
        linarith
      · have h2 : A.card = 2 := le_antisymm h3 hg.1
        have hx' := Finset.mem_filter.1 (hτ hx)
        have hin : inside (cfam (col G χ) l j (i + 1)) A = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro D hD
          have hDA := (Finset.mem_filter.1 hD).2
          have hD2 := ((chier hV (col G χ) l j).forest (i + 1)).1 D (Finset.mem_filter.1 hD).1
          have := Finset.eq_of_subset_of_card_le hDA (by omega)
          exact hx'.2 D hD (this ▸ hx'.1)
        have his : iso (cfam (col G χ) l j (i + 1)) A = A := by
          unfold iso; rw [hin]; simp
        have hp : pot (cfam (col G χ) l j (i + 1)) A = 4 := by
          unfold pot pieces; rw [hin, his, h2]; simp
        rw [hp, cnt_opairs]
        have hτA : τ ⊆ A := fun y hy => (Finset.mem_filter.1 (hτ hy)).1
        have h4 : ∑ x ∈ A \ τ, degIn (cntM (col G χ j) (cfam (col G χ) l j (i + 1))) A x ≤ ∑ x ∈ A \ τ, 1 := by
          apply Finset.sum_le_sum
          intro y hy
          have hyA := (Finset.mem_sdiff.1 hy).1
          classical
          have : degIn (cntM (col G χ j) (cfam (col G χ) l j (i + 1))) A y ≤ (A.erase y).card := by
            unfold degIn
            apply Finset.card_le_card
            intro z hz
            rw [Finset.mem_filter] at hz
            exact Finset.mem_erase.2 ⟨hz.2.ne', hz.1⟩
          rw [Finset.card_erase_of_mem hyA] at this
          omega
        rw [← Finset.card_eq_sum_ones] at h4
        have h5 := Finset.sum_sdiff hτA (f := degIn (cntM (col G χ j) (cfam (col G χ) l j (i + 1))) A)
        have h6 := Finset.card_sdiff_add_card_eq_card hτA
        rw [← h5]
        push_cast
        have h7 : (∑ x ∈ A \ τ, (degIn (cntM (col G χ j) (cfam (col G χ) l j (i + 1))) A x : ℤ)) ≤ ((A \ τ).card : ℤ) := by
          exact_mod_cast h4
        have h8 : ((A \ τ).card : ℤ) + τ.card = 2 := by rw [h2] at h6; exact_mod_cast h6
        have h9 : (0 : ℤ) ≤ ((A \ τ).card : ℤ) := by positivity
        linarith
  · have h1 := critical_bound' _ _ _ hcr
    rw [hbl] at h1
    rw [hpot, hiso] at h1
    have h2 : (2 * τ.card : ℤ) - ∑ x ∈ τ, (degIn (cntM (col G χ j) (cfam (col G χ) l j (i + 1))) A x : ℤ)
        ≤ ∑ x ∈ τ, ((2 - degIn (cntM (col G χ j) (cfam (col G χ) l j (i + 1))) A x : ℕ) : ℤ) := by
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro x _
      omega
    have h3 := Finset.sum_le_sum_of_subset_of_nonneg hτ (f := fun x =>
      ((2 - degIn (cntM (col G χ j) (cfam (col G χ) l j (i + 1))) A x : ℕ) : ℤ)) (fun _ _ _ => by positivity)
    have h4 : (0 : ℤ) ≤ ∑ x ∈ iso (cfam (col G χ) l j (i + 1)) A,
      ((2 - degIn (cntM (col G χ j) (cfam (col G χ) l j (i + 1))) A x : ℕ) : ℤ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith

end Packing
